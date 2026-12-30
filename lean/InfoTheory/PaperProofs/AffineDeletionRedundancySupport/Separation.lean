import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.Converse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Positive-Fraction Rate Separation (Theorem 3)

Formalizes Section V of *Sharp Redundancy of Binary Affine Deletion Codes*:
- `card_superseqs_eq`: exact supersequence count `∑_{i=0}^{n-m} C(n, i)` for any `w : Fin m → 𝔽₂`.
- `sum_choose_le_two_pow_entropy`: `∑_{i=0}^t C(n, i) ≤ 2^{n H_2(t/n)}` for `0 < t ≤ n/2`.
- `exists_unrestricted_code_card_ge`: greedy packing lower bound on unrestricted `t`-deletion codes.
- `affine_rate_loss_liminf`, `unrestricted_rate_loss_limsup`, and `strict_separation_small_delta`
  (Theorem 3).
-/

namespace InfoTheory.PaperProofs.AffineDeletionRedundancy

open scoped BigOperators
open Filter Topology
attribute [local instance] Classical.propDecidable

/-- Binary entropy function `H₂(p) = -p log₂ p - (1 - p) log₂(1 - p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

/-! ### 1. Exact supersequence count and subsequence upper bound -/

theorem isSubseq_zero {n : ℕ} (w : Fin 0 → ZMod 2) (x : Fin n → ZMod 2) : IsSubseq w x :=
  ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩

theorem isSubseq_succ_iff_eq {m n : ℕ} (w : Fin (m + 1) → ZMod 2) (x : Fin (n + 1) → ZMod 2)
    (h0 : x 0 = w 0) :
    IsSubseq w x ↔ IsSubseq (fun j => w j.succ) (fun j => x j.succ) := by
  constructor
  · rintro ⟨f, hf, hfx⟩
    have hf_pos : ∀ j : Fin m, 0 < (f j.succ).1 := fun j =>
      lt_of_le_of_lt (Nat.zero_le _) (hf (Fin.succ_pos j))
    refine ⟨fun j => ⟨(f j.succ).1 - 1, by have := (f j.succ).2; have := hf_pos j; omega⟩, ?_, ?_⟩
    · intro a b hab
      show (f a.succ).1 - 1 < (f b.succ).1 - 1
      have hlt : (f a.succ).1 < (f b.succ).1 := hf (Fin.succ_lt_succ_iff.mpr hab)
      have ha := hf_pos a
      omega
    · intro j
      have hpred : (⟨(f j.succ).1 - 1, by have := (f j.succ).2; have := hf_pos j; omega⟩ : Fin n).succ =
          f j.succ := by
        apply Fin.ext; simp; have := hf_pos j; omega
      change x (⟨(f j.succ).1 - 1, _⟩ : Fin n).succ = w j.succ
      rw [hpred]
      exact hfx j.succ
  · rintro ⟨g, hg, hgx⟩
    refine ⟨Fin.cases 0 (fun j => (g j).succ), ?_, ?_⟩
    · intro a b hab
      revert hab
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · intro h; exact absurd h (lt_irrefl _)
      · intro _; exact Fin.succ_pos _
      · intro h; exact absurd h (not_lt_of_ge (Fin.zero_le _))
      · intro h; exact Fin.succ_lt_succ_iff.mpr (hg (Fin.succ_lt_succ_iff.mp h))
    · intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact h0
      · exact hgx j

theorem isSubseq_succ_iff_ne {m n : ℕ} (w : Fin (m + 1) → ZMod 2) (x : Fin (n + 1) → ZMod 2)
    (h0 : x 0 ≠ w 0) :
    IsSubseq w x ↔ IsSubseq w (fun j => x j.succ) := by
  constructor
  · rintro ⟨f, hf, hfx⟩
    have hf_pos : ∀ k : Fin (m + 1), 0 < (f k).1 := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        by_contra hle
        have hf0 : f 0 = 0 := Fin.ext (by change (f 0).1 = 0; omega)
        have hfx0 := hfx 0
        rw [hf0] at hfx0
        exact h0 hfx0
      · have h0lt : (0 : Fin (m + 1)) < k := Fin.pos_iff_ne_zero.mpr hk0
        exact lt_of_le_of_lt (Nat.zero_le _) (hf h0lt)
    refine ⟨fun k => ⟨(f k).1 - 1, by have := (f k).2; have := hf_pos k; omega⟩, ?_, ?_⟩
    · intro a b hab
      show (f a).1 - 1 < (f b).1 - 1
      have hlt : (f a).1 < (f b).1 := hf hab
      have ha := hf_pos a
      omega
    · intro k
      have hpred : (⟨(f k).1 - 1, by have := (f k).2; have := hf_pos k; omega⟩ : Fin n).succ = f k := by
        apply Fin.ext; simp; have := hf_pos k; omega
      change x (⟨(f k).1 - 1, _⟩ : Fin n).succ = w k
      rw [hpred]
      exact hfx k
  · rintro ⟨g, hg, hgx⟩
    refine ⟨fun k => (g k).succ, fun a b hab => Fin.succ_lt_succ_iff.mpr (hg hab), hgx⟩

theorem not_isSubseq_of_gt {m n : ℕ} (h : n < m) (w : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    ¬ IsSubseq w x := by
  rintro ⟨f, hf, _⟩
  have hle := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at hle
  omega

/-- Pascal identity for partial binomial sums:
`∑_{i=0}^{k+1} C(n+1, i) = ∑_{i=0}^{k+1} C(n, i) + ∑_{i=0}^k C(n, i)`. -/
theorem sum_choose_succ_eq (n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (n + 1).choose i =
      (∑ i ∈ Finset.range (k + 1), n.choose i) + ∑ i ∈ Finset.range k, n.choose i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := Finset.sum_range_succ (fun i => n.choose i) (k + 1)
    have h2 := Finset.sum_range_succ (fun i => n.choose i) k
    have hch : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
    omega

/-- Exact supersequence count: every binary word of length `m ≤ n` is a subsequence of
exactly `∑_{i=0}^{n-m} C(n, i)` binary words of length `n`. -/
theorem card_superseqs_eq : ∀ {n m : ℕ}, m ≤ n → ∀ (w : Fin m → ZMod 2),
    (Finset.univ.filter (fun x : Fin n → ZMod 2 => IsSubseq w x)).card =
      ∑ i ∈ Finset.range (n - m + 1), n.choose i := by
  intro n
  induction n with
  | zero =>
    intro m hm w
    have hm0 : m = 0 := by omega
    subst hm0
    have hfilt : Finset.univ.filter (fun x : Fin 0 → ZMod 2 => IsSubseq w x) = Finset.univ := by
      ext x; simp [isSubseq_zero]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | succ n ih =>
    intro m hm w
    cases m with
    | zero =>
      have hfilt : Finset.univ.filter (fun x : Fin (n + 1) → ZMod 2 => IsSubseq w x) = Finset.univ := by
        ext x; simp [isSubseq_zero]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.sub_zero,
        Nat.sum_range_choose]
    | succ m =>
      classical
      let S := Finset.univ.filter (fun x : Fin (n + 1) → ZMod 2 => IsSubseq w x)
      let S_eq := S.filter (fun x => x 0 = w 0)
      let S_ne := S.filter (fun x => x 0 ≠ w 0)
      have hsplit : S.card = S_eq.card + S_ne.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [S_eq, S_ne, Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      -- Bijection between S_eq and superseqs of tail(w) of length n
      let T_eq := Finset.univ.filter (fun y : Fin n → ZMod 2 => IsSubseq (fun j => w j.succ) y)
      have hcard_eq : S_eq.card = T_eq.card := by
        refine Finset.card_bij (fun x _ => fun j => x j.succ) ?_ ?_ ?_
        · intro x hx
          simp only [S_eq, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [T_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (isSubseq_succ_iff_eq w x hx.2).mp hx.1
        · intro x₁ hx₁ x₂ hx₂ htail
          have h1 : x₁ 0 = w 0 := (Finset.mem_filter.mp hx₁).2
          have h2 : x₂ 0 = w 0 := (Finset.mem_filter.mp hx₂).2
          ext i
          refine Fin.cases ?_ (fun j => congrFun htail j) i
          rw [h1, h2]
        · intro y hy
          simp only [T_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨Fin.cases (w 0) y, ?_, by ext j; rfl⟩
          simp only [S_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(isSubseq_succ_iff_eq w (Fin.cases (w 0) y) rfl).mpr hy, rfl⟩
      -- Bijection between S_ne and superseqs of w of length n
      let T_ne := Finset.univ.filter (fun y : Fin n → ZMod 2 => IsSubseq w y)
      have hcard_ne : S_ne.card = T_ne.card := by
        refine Finset.card_bij (fun x _ => fun j => x j.succ) ?_ ?_ ?_
        · intro x hx
          simp only [S_ne, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [T_ne, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (isSubseq_succ_iff_ne w x hx.2).mp hx.1
        · intro x₁ hx₁ x₂ hx₂ htail
          have h1 : x₁ 0 ≠ w 0 := (Finset.mem_filter.mp hx₁).2
          have h2 : x₂ 0 ≠ w 0 := (Finset.mem_filter.mp hx₂).2
          have h0eq : x₁ 0 = x₂ 0 := by
            have h1' : x₁ 0 = w 0 + 1 := by
              have hne : x₁ 0 - w 0 ≠ 0 := sub_ne_zero.mpr h1
              have hsub := zmod2_eq_one_of_ne_zero hne
              have := congrArg (· + w 0) hsub
              simpa [add_comm] using this
            have h2' : x₂ 0 = w 0 + 1 := by
              have hne : x₂ 0 - w 0 ≠ 0 := sub_ne_zero.mpr h2
              have hsub := zmod2_eq_one_of_ne_zero hne
              have := congrArg (· + w 0) hsub
              simpa [add_comm] using this
            rw [h1', h2']
          ext i
          refine Fin.cases h0eq (fun j => congrFun htail j) i
        · intro y hy
          simp only [T_ne, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hne : w 0 + 1 ≠ w 0 := by
            intro h
            have h1 : (1 : ZMod 2) = 0 := by
              have := congrArg (· - w 0) h
              simpa using this
            exact absurd h1 (by decide)
          refine ⟨Fin.cases (w 0 + 1) y, ?_, by ext j; rfl⟩
          simp only [S_ne, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(isSubseq_succ_iff_ne w (Fin.cases (w 0 + 1) y) (by simpa using hne)).mpr hy,
            by simpa using hne⟩
      rw [hsplit, hcard_eq, hcard_ne]
      have heq_ih := ih (by omega : m ≤ n) (fun j => w j.succ)
      by_cases hmn : m + 1 ≤ n
      · have hne_ih := ih hmn w
        have hsub : n + 1 - (m + 1) = n - m := by omega
        have hsub2 : n - (m + 1) + 1 = n - m := by omega
        rw [heq_ih, hne_ih, hsub, hsub2, sum_choose_succ_eq]
      · have hmn_eq : m = n := by omega
        subst hmn_eq
        have hTne_empty : T_ne = ∅ := by
          ext y
          simp only [T_ne, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          exact not_isSubseq_of_gt (Nat.lt_succ_self m) w y
        rw [heq_ih, hTne_empty, Finset.card_empty]
        simp

/-- Every word of length `n` has at most `C(n, t)` subsequences of length `n - t`. -/
theorem card_subseqs_le {n t : ℕ} (ht : t ≤ n) (x : Fin n → ZMod 2) :
    (Finset.univ.filter (fun w : Fin (n - t) → ZMod 2 => IsSubseq w x)).card ≤ n.choose t := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard (n - t)
  let restrict : {A : Finset (Fin n) // A ∈ P} → (Fin (n - t) → ZMod 2) := fun A =>
    fun k => x (A.1.orderEmbOfFin (Finset.mem_powersetCard.mp A.2).2 k)
  have hsub : Finset.univ.filter (fun w : Fin (n - t) → ZMod 2 => IsSubseq w x) ⊆
      Finset.univ.image restrict := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨f, hf, hfx⟩
    let A : Finset (Fin n) := Finset.univ.image f
    have hAcard : A.card = n - t := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
    have hAmem : A ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩
    refine Finset.mem_image.mpr ⟨⟨A, hAmem⟩, Finset.mem_univ _, ?_⟩
    -- f and A.orderEmbOfFin hAcard are both strictly monotone bijections Fin (n - t) → A
    have hfeq : ∀ k, A.orderEmbOfFin hAcard k = f k := by
      have hsurj : Function.Surjective (fun k => (⟨f k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩ : A)) := by
        rintro ⟨y, hy⟩
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
        exact ⟨k, rfl⟩
      let iso1 : Fin (n - t) ≃o A :=
        StrictMono.orderIsoOfSurjective
          (fun k => ⟨f k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩)
          (fun a b hab => hf hab) hsurj
      let iso2 : Fin (n - t) ≃o A := A.orderIsoOfFin hAcard
      have hiso : iso2 = iso1 := Subsingleton.elim _ _
      intro k
      have hk := congrArg (fun φ : Fin (n - t) ≃o A => (φ k).1) hiso
      exact hk
    ext k
    change x (A.orderEmbOfFin hAcard k) = w k
    rw [hfeq k, hfx k]
  calc (Finset.univ.filter (fun w : Fin (n - t) → ZMod 2 => IsSubseq w x)).card
      ≤ (Finset.univ.image restrict).card := Finset.card_le_card hsub
    _ ≤ Fintype.card {A : Finset (Fin n) // A ∈ P} := Finset.card_image_le
    _ = P.card := Fintype.card_coe P
    _ = n.choose (n - t) := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = n.choose t := Nat.choose_symm ht

/-- Confusable ball size: at most `C(n, t) * ∑_{i=0}^t C(n, i)` words share a length-`(n - t)`
subsequence with `x`. -/
theorem card_confusable_le {n t : ℕ} (ht : t ≤ n) (x : Fin n → ZMod 2) :
    (Finset.univ.filter (fun y : Fin n → ZMod 2 => HasCommonSubseq x y (n - t))).card ≤
      n.choose t * ∑ i ∈ Finset.range (t + 1), n.choose i := by
  classical
  let subX := Finset.univ.filter (fun w : Fin (n - t) → ZMod 2 => IsSubseq w x)
  have hsub : Finset.univ.filter (fun y : Fin n → ZMod 2 => HasCommonSubseq x y (n - t)) ⊆
      subX.biUnion (fun w => Finset.univ.filter (fun y : Fin n → ZMod 2 => IsSubseq w y)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [hasCommonSubseq_iff] at hy
    rcases hy.2 with ⟨w, hwx, hwy⟩
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩⟩
  calc (Finset.univ.filter (fun y : Fin n → ZMod 2 => HasCommonSubseq x y (n - t))).card
      ≤ (subX.biUnion (fun w => Finset.univ.filter (fun y : Fin n → ZMod 2 => IsSubseq w y))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ w ∈ subX, (Finset.univ.filter (fun y : Fin n → ZMod 2 => IsSubseq w y)).card :=
        Finset.card_biUnion_le
    _ = ∑ _w ∈ subX, ∑ i ∈ Finset.range (t + 1), n.choose i := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have h := card_superseqs_eq (Nat.sub_le n t) w
        have hsub_eq : n - (n - t) = t := Nat.sub_sub_self ht
        rw [h, hsub_eq]
    _ = subX.card * ∑ i ∈ Finset.range (t + 1), n.choose i := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n.choose t * ∑ i ∈ Finset.range (t + 1), n.choose i :=
        Nat.mul_le_mul_right _ (card_subseqs_le ht x)

/-! ### 2. Greedy packing bound -/

theorem hasCommonSubseq_refl {n m : ℕ} (hm : m ≤ n) (x : Fin n → ZMod 2) :
    HasCommonSubseq x x m :=
  ⟨Fin.castLE hm, Fin.castLE hm,
    fun _ _ h => h, fun _ _ h => h, fun _ => rfl⟩

theorem hasCommonSubseq_symm {n m : ℕ} {x y : Fin n → ZMod 2} (h : HasCommonSubseq x y m) :
    HasCommonSubseq y x m := by
  rcases h with ⟨f, g, hf, hg, hfg⟩
  exact ⟨g, f, hg, hf, fun k => (hfg k).symm⟩

theorem exists_greedy_packing {n t B : ℕ} (ht : t ≤ n)
    (hB : ∀ x : Fin n → ZMod 2,
      (Finset.univ.filter (fun y : Fin n → ZMod 2 => HasCommonSubseq x y (n - t))).card ≤ B) :
    ∀ k : ℕ, ∀ U : Finset (Fin n → ZMod 2), U.card = k →
      ∃ C : Finset (Fin n → ZMod 2), C ⊆ U ∧ CorrectsDeletions t (C : Set (Fin n → ZMod 2)) ∧
        U.card ≤ C.card * B := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U hUk
    by_cases hU : U.Nonempty
    · obtain ⟨x, hxU⟩ := hU
      let ball := U.filter (fun y => HasCommonSubseq x y (n - t))
      let U' := U \ ball
      have hx_ball : x ∈ ball :=
        Finset.mem_filter.mpr ⟨hxU, hasCommonSubseq_refl (Nat.sub_le n t) x⟩
      have hball_sub : ball ⊆ U := Finset.filter_subset _ _
      have hball_pos : 0 < ball.card := Finset.card_pos.mpr ⟨x, hx_ball⟩
      have hball_le_B : ball.card ≤ B := by
        calc ball.card ≤ (Finset.univ.filter (fun y => HasCommonSubseq x y (n - t))).card :=
              Finset.card_le_card (fun y hy =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
          _ ≤ B := hB x
      have hU'card : U'.card = U.card - ball.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hball_sub]
      have hball_le_U : ball.card ≤ U.card := Finset.card_le_card hball_sub
      obtain ⟨C', hC'sub, hC'corr, hC'pack⟩ := ih U'.card (by omega) U' rfl
      have hx_not_C' : x ∉ C' := fun h =>
        (Finset.mem_sdiff.mp (hC'sub h)).2 hx_ball
      refine ⟨insert x C', Finset.insert_subset_iff.mpr ⟨hxU, hC'sub.trans Finset.sdiff_subset⟩, ?_, ?_⟩
      · intro a ha b hb hab hcomm
        simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · exact hab rfl
        · exact (Finset.mem_sdiff.mp (hC'sub hb')).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hC'sub hb')).1, hcomm⟩)
        · exact (Finset.mem_sdiff.mp (hC'sub ha')).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hC'sub ha')).1, hasCommonSubseq_symm hcomm⟩)
        · exact hC'corr a ha' b hb' hab hcomm
      · rw [Finset.card_insert_of_notMem hx_not_C', Nat.add_mul, one_mul]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      exact ⟨∅, Finset.Subset.refl _, fun _ hx => False.elim (by simp at hx), by simp⟩

/-! ### 3. Binomial entropy bound -/

theorem sum_choose_le_two_pow_entropy {n t : ℕ} (ht0 : 0 < t) (ht2 : 2 * t ≤ n) :
    ((∑ i ∈ Finset.range (t + 1), n.choose i : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set p : ℝ := (t : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := div_pos (by exact_mod_cast ht0) hn_pos
  have hp_le_half : p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht2
    linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have hp_le_1mp : p ≤ 1 - p := by linarith
  have hterm : ∀ i ∈ Finset.range (t + 1),
      p ^ t * (1 - p) ^ (n - t) ≤ p ^ i * (1 - p) ^ (n - i) := by
    intro i hi
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit1 : p ^ t = p ^ i * p ^ (t - i) := by
      rw [← pow_add, Nat.add_sub_of_le hit]
    have hsplit2 : (1 - p) ^ (n - i) = (1 - p) ^ (n - t) * (1 - p) ^ (t - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit1, hsplit2]
    have hpow : p ^ (t - i) ≤ (1 - p) ^ (t - i) :=
      pow_le_pow_left₀ (le_of_lt hp_pos) hp_le_1mp _
    have hnonneg : 0 ≤ p ^ i * (1 - p) ^ (n - t) := by positivity
    calc p ^ i * p ^ (t - i) * (1 - p) ^ (n - t)
        = (p ^ i * (1 - p) ^ (n - t)) * p ^ (t - i) := by ring
      _ ≤ (p ^ i * (1 - p) ^ (n - t)) * (1 - p) ^ (t - i) :=
          mul_le_mul_of_nonneg_left hpow hnonneg
      _ = p ^ i * ((1 - p) ^ (n - t) * (1 - p) ^ (t - i)) := by ring
  have hbinom : ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : ℝ) * (p ^ i * (1 - p) ^ (n - i)) = 1 := by
    have h := add_pow p (1 - p) n
    have hp1 : p + (1 - p) = 1 := by ring
    rw [hp1, one_pow] at h
    exact (Finset.sum_congr rfl fun i _ => by ring).trans h.symm
  have hsub : Finset.range (t + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  have hsum_le_one :
      (∑ i ∈ Finset.range (t + 1), ((n.choose i : ℕ) : ℝ)) * (p ^ t * (1 - p) ^ (n - t)) ≤ 1 := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ Finset.range (t + 1), ((n.choose i : ℕ) : ℝ) * (p ^ t * (1 - p) ^ (n - t))
        ≤ ∑ i ∈ Finset.range (t + 1), ((n.choose i : ℕ) : ℝ) * (p ^ i * (1 - p) ^ (n - i)) := by
          refine Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : ℝ) * (p ^ i * (1 - p) ^ (n - i)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
      _ = 1 := hbinom
  have hprob_eq : p ^ t * (1 - p) ^ (n - t) = (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy p)) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have h1 : p ^ t = (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 p) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [Real.logb]
      field_simp [hlog2]
    have h2 : (1 - p) ^ (n - t) = (2 : ℝ) ^ (((n - t : ℕ) : ℝ) * Real.logb 2 (1 - p)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1mp_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [Real.logb]
      field_simp [hlog2]
    rw [h1, h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hnt : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
    rw [hnt]
    unfold binaryEntropy
    have hnp : (n : ℝ) * p = (t : ℝ) := by
      dsimp [p]; field_simp [ne_of_gt hn_pos]
    have hn1mp : (n : ℝ) * (1 - p) = (n : ℝ) - (t : ℝ) := by linarith
    calc (t : ℝ) * Real.logb 2 p + ((n : ℝ) - (t : ℝ)) * Real.logb 2 (1 - p)
        = (n : ℝ) * p * Real.logb 2 p + (n : ℝ) * (1 - p) * Real.logb 2 (1 - p) := by
          rw [hnp, hn1mp]
      _ = -((n : ℝ) * (-p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p))) := by ring
  rw [hprob_eq] at hsum_le_one
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * binaryEntropy p) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hsum_le_one (le_of_lt hpos2)
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero,
    mul_one, one_mul] at hmul
  rw [Nat.cast_sum]
  exact hmul

theorem unrestricted_redundancy_le_two_entropy {n t : ℕ} (ht0 : 0 < t) (ht2 : 2 * t ≤ n) :
    minUnrestrictedRedundancy n t ≤ 2 * (n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ)) := by
  have ht : t ≤ n := by omega
  let B := n.choose t * ∑ i ∈ Finset.range (t + 1), n.choose i
  obtain ⟨C, _, hCcorr, hpack⟩ := exists_greedy_packing ht (fun x => card_confusable_le ht x)
    (Finset.univ : Finset (Fin n → ZMod 2)).card Finset.univ rfl
  have hUcard : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hUcard] at hpack
  have hCne : C.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.card_empty, zero_mul] at hpack
    have : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  have hchoose_le : ((n.choose t : ℕ) : ℝ) ≤ ((∑ i ∈ Finset.range (t + 1), n.choose i : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self t))
  have hsum_le := sum_choose_le_two_pow_entropy ht0 ht2
  have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ))) := by
    have h1 : (B : ℝ) = ((n.choose t : ℕ) : ℝ) * ((∑ i ∈ Finset.range (t + 1), n.choose i : ℕ) : ℝ) := by
      simp [B]
    rw [h1]
    calc ((n.choose t : ℕ) : ℝ) * ((∑ i ∈ Finset.range (t + 1), n.choose i : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ))) *
          (2 : ℝ) ^ ((n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ))) :=
          mul_le_mul (hchoose_le.trans hsum_le) hsum_le (Nat.cast_nonneg _)
            (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      _ = (2 : ℝ) ^ (2 * (n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  have hpack_r : (2 : ℝ) ^ n ≤ (C.card : ℝ) * (B : ℝ) := by exact_mod_cast hpack
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hCne.card_pos
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    have h1 : 0 < n.choose t := Nat.choose_pos ht
    have h2 : 0 < ∑ i ∈ Finset.range (t + 1), n.choose i := by
      calc 0 < n.choose t := h1
        _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_self t))
    exact_mod_cast Nat.mul_pos h1 h2
  have hlog : (n : ℝ) ≤ Real.logb 2 (C.card : ℝ) + 2 * (n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ)) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ n) ≤ Real.logb 2 ((C.card : ℝ) * (B : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (pow_pos (by norm_num) n) hpack_r
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (ne_of_gt hCpos) (ne_of_gt hBpos)] at h1
    have h2 : Real.logb 2 (B : ℝ) ≤ 2 * (n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ)) := by
      calc Real.logb 2 (B : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (2 * (n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ)))) :=
            Real.logb_le_logb_of_le (by norm_num) hBpos hB_le
        _ = 2 * (n : ℝ) * binaryEntropy ((t : ℝ) / (n : ℝ)) := by
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  have hmin := minUnrestrictedRedundancy_le C hCne hCcorr
  linarith

/-! ### 4. Theorem 3: Asymptotic constant-fraction rate bounds and strict separation -/

theorem tendsto_floor_div_nat (δ : ℝ) (hδ : 0 ≤ δ) :
    Tendsto (fun n : ℕ => (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 δ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun n : ℕ => 1 / (n : ℝ)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (⌊δ * (n : ℝ)⌋₊ : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (mul_nonneg hδ (le_of_lt hn_pos))
    have h2 : δ * (n : ℝ) - 1 < (⌊δ * (n : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (δ * (n : ℝ))
      linarith
    have h1' : -(1 / (n : ℝ)) ≤ (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - δ := by
      have hdiv : (δ * (n : ℝ) - 1) / (n : ℝ) ≤ (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (le_of_lt h2) (le_of_lt hn_pos)
      have heq : (δ * (n : ℝ) - 1) / (n : ℝ) = δ - 1 / (n : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hn_pos)]
      linarith
    have h2' : (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - δ ≤ 1 / (n : ℝ) := by
      have hdiv : (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ≤ δ := by
        rw [div_le_iff₀ hn_pos]; exact h1
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_le]
    exact ⟨h1', h2'⟩
  · exact (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0))

/-- **Theorem 3 (Part 1)** (`th:gap`): For `0 < δ < 1/2` and `t = ⌊δ n⌋`,
`liminf_{n → ∞} A_t(n) / n ≥ 2 √(2 δ (1 + 2 δ)) - 6 δ`. -/
theorem affine_rate_loss_liminf {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      2 * Real.sqrt (2 * δ * (1 + 2 * δ)) - 6 * δ - ε ≤
        (minAffineRedundancy n ⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) := by
  have hlim_t : Tendsto (fun n : ℕ => (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 δ) :=
    tendsto_floor_div_nat δ (le_of_lt hδ0)
  have hlim_inv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim_s : Tendsto (fun n : ℕ => ((2 * ⌊δ * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (2 * δ)) := by
    have h_ev : ∀ᶠ n : ℕ in atTop,
        ((2 * ⌊δ * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ) =
        2 * ((⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) - 1 / (n : ℝ) := by
      have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊δ * (n : ℝ)⌋₊ := by
        filter_upwards [eventually_ge_atTop (Nat.ceil (1 / δ))] with n hn
        have hle : 1 / δ ≤ (n : ℝ) := (Nat.le_ceil (1 / δ)).trans (Nat.cast_le.mpr hn)
        have hmul : 1 ≤ δ * (n : ℝ) := by
          calc (1 : ℝ) = δ * (1 / δ) := by field_simp [ne_of_gt hδ0]
            _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left hle (le_of_lt hδ0)
        exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hmul).ne'
      filter_upwards [h1, eventually_gt_atTop (0 : ℕ)] with n h1n hn
      have hsub : ((2 * ⌊δ * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) = 2 * (⌊δ * (n : ℝ)⌋₊ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hsub, sub_div, mul_div_assoc]
    refine Filter.Tendsto.congr' (h_ev.mono fun _ h => h.symm) ?_
    simpa using (hlim_t.const_mul 2).sub hlim_inv
  have hlim_rhs : Tendsto (fun n : ℕ =>
      2 * Real.sqrt ((((2 * ⌊δ * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (1 + (((2 * ⌊δ * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) + 1 / (n : ℝ))) -
      3 * (((2 * ⌊δ * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ))) atTop
      (𝓝 (2 * Real.sqrt (2 * δ * (1 + 2 * δ)) - 6 * δ)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hlim_s).add hlim_inv
    have h2 := hlim_s.mul h1
    have h3 := (Real.continuous_sqrt.tendsto _).comp h2
    have h4 := (h3.const_mul 2).sub (hlim_s.const_mul 3)
    have hlim_eq : 2 * Real.sqrt (2 * δ * (1 + 2 * δ + 0)) - 3 * (2 * δ) =
        2 * Real.sqrt (2 * δ * (1 + 2 * δ)) - 6 * δ := by
      rw [add_zero]; ring
    rw [hlim_eq] at h4
    exact h4
  intro ε hε
  have hclose : ∀ᶠ n : ℕ in atTop,
      2 * Real.sqrt (2 * δ * (1 + 2 * δ)) - 6 * δ - ε ≤
      2 * Real.sqrt ((((2 * ⌊δ * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (1 + (((2 * ⌊δ * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) + 1 / (n : ℝ))) -
      3 * (((2 * ⌊δ * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) := by
    have hmem := hlim_rhs.eventually (Ici_mem_nhds (show 2 * Real.sqrt (2 * δ * (1 + 2 * δ)) - 6 * δ - ε <
      2 * Real.sqrt (2 * δ * (1 + 2 * δ)) - 6 * δ by linarith))
    exact hmem
  have ht_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊δ * (n : ℝ)⌋₊ := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (1 / δ))] with n hn
    have hle : 1 / δ ≤ (n : ℝ) := (Nat.le_ceil (1 / δ)).trans (Nat.cast_le.mpr hn)
    have hmul : 1 ≤ δ * (n : ℝ) := by
      calc (1 : ℝ) = δ * (1 / δ) := by field_simp [ne_of_gt hδ0]
        _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left hle (le_of_lt hδ0)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hmul).ne'
  filter_upwards [hclose, ht_ge1, eventually_gt_atTop (0 : ℕ)] with n hcl h1n hn
  have htn : ⌊δ * (n : ℝ)⌋₊ ≤ n := by
    have : δ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast this)
  have hconv := affine_deletion_converse h1n htn
  set s := 2 * ⌊δ * (n : ℝ)⌋₊ - 1
  have hconv_r : 2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1)) - 3 * (s : ℝ) ≤
      (minAffineRedundancy n ⌊δ * (n : ℝ)⌋₊ : ℝ) := by
    have hceil : 2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1)) ≤
        (⌈2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1))⌉ : ℝ) := Int.le_ceil _
    have hconv_cast : (⌈2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1))⌉ : ℝ) - 3 * (s : ℝ) ≤
        (minAffineRedundancy n ⌊δ * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hconv
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : (2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1)) - 3 * (s : ℝ)) / (n : ℝ) ≤
      (minAffineRedundancy n ⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hconv_r (le_of_lt hn_pos)
  have hsqrt_div : Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1)) / (n : ℝ) =
      Real.sqrt (((s : ℝ) / (n : ℝ)) * (1 + (s : ℝ) / (n : ℝ) + 1 / (n : ℝ))) := by
    have h1 : Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1)) / (n : ℝ) =
        Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1)) / Real.sqrt ((n : ℝ) ^ 2) := by
      rw [Real.sqrt_sq (le_of_lt hn_pos)]
    rw [h1, ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [ne_of_gt hn_pos]
  have hrewrite : (2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1)) - 3 * (s : ℝ)) / (n : ℝ) =
      2 * Real.sqrt (((s : ℝ) / (n : ℝ)) * (1 + (s : ℝ) / (n : ℝ) + 1 / (n : ℝ))) -
      3 * ((s : ℝ) / (n : ℝ)) := by
    rw [sub_div, mul_div_assoc, hsqrt_div, mul_div_assoc]
  linarith

/-- **Theorem 3 (Part 2)** (`th:gap`): For `0 < δ < 1/2` and `t = ⌊δ n⌋`,
`limsup_{n → ∞} r_t(n) / n ≤ 2 H₂(δ)`. -/
theorem unrestricted_rate_loss_limsup {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      minUnrestrictedRedundancy n ⌊δ * (n : ℝ)⌋₊ / (n : ℝ) ≤ 2 * binaryEntropy δ + ε := by
  have hlim_t : Tendsto (fun n : ℕ => (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 δ) :=
    tendsto_floor_div_nat δ (le_of_lt hδ0)
  have hcont : ContinuousAt binaryEntropy δ := by
    unfold binaryEntropy
    have h1 : ContinuousAt (fun p => -p * Real.logb 2 p) δ :=
      continuousAt_id.neg.mul (Real.continuousAt_logb (ne_of_gt hδ0))
    have h2 : ContinuousAt (fun p => (1 - p) * Real.logb 2 (1 - p)) δ :=
      (continuousAt_const.sub continuousAt_id).mul
        ((Real.continuousAt_logb (by linarith : 1 - δ ≠ 0)).comp (continuousAt_const.sub continuousAt_id))
    exact h1.sub h2
  have hlim_H : Tendsto (fun n : ℕ => 2 * binaryEntropy ((⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)))
      atTop (𝓝 (2 * binaryEntropy δ)) :=
    (hcont.tendsto.comp hlim_t).const_mul 2
  intro ε hε
  have hclose : ∀ᶠ n : ℕ in atTop,
      2 * binaryEntropy ((⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) ≤ 2 * binaryEntropy δ + ε :=
    hlim_H.eventually (Iic_mem_nhds (by linarith))
  have ht_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊δ * (n : ℝ)⌋₊ := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (1 / δ))] with n hn
    have hle : 1 / δ ≤ (n : ℝ) := (Nat.le_ceil (1 / δ)).trans (Nat.cast_le.mpr hn)
    have hmul : 1 ≤ δ * (n : ℝ) := by
      calc (1 : ℝ) = δ * (1 / δ) := by field_simp [ne_of_gt hδ0]
        _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left hle (le_of_lt hδ0)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hmul).ne'
  filter_upwards [hclose, ht_ge1, eventually_gt_atTop (0 : ℕ)] with n hcl h1n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht2 : 2 * ⌊δ * (n : ℝ)⌋₊ ≤ n := by
    have h1 : (⌊δ * (n : ℝ)⌋₊ : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : 2 * (⌊δ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h2
  have hbound := unrestricted_redundancy_le_two_entropy h1n ht2
  have hdiv : minUnrestrictedRedundancy n ⌊δ * (n : ℝ)⌋₊ / (n : ℝ) ≤
      2 * binaryEntropy ((⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) := by
    rw [div_le_iff₀ hn_pos]
    linarith
  exact hdiv.trans hcl

/-- **Theorem 3 (Part 3)** (`th:gap`): Strict separation for every sufficiently small `δ > 0`:
`2 H₂(δ) < 2 √(2 δ (1 + 2 δ)) - 6 δ`. -/
theorem strict_separation_small_delta :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        2 * binaryEntropy δ < 2 * Real.sqrt (2 * δ * (1 + 2 * δ)) - 6 * δ := by
  refine ⟨1 / 10000, by norm_num, by norm_num, ?_⟩
  intro δ hδ0 hδ1
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at h
    linarith
  have h1mp_pos : 0 < 1 - δ := by linarith
  -- Bound -log(1 - δ) ≤ 2 δ for δ ≤ 1/2
  have hlog1m : -Real.log (1 - δ) ≤ 2 * δ := by
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1mp_pos)
    rw [Real.log_div one_ne_zero (ne_of_gt h1mp_pos), Real.log_one, zero_sub] at h
    have h2 : 1 / (1 - δ) - 1 ≤ 2 * δ := by
      rw [div_sub_one (ne_of_gt h1mp_pos), div_le_iff₀ h1mp_pos]
      nlinarith
    linarith
  -- Bound -log δ = 4 * log(δ^(-1/4)) ≤ 4 * (δ^(-1/4) - 1) ≤ 4 / (δ^(1/4))
  -- Even simpler: use s = √δ, so s < 1/100, and -log δ = 2 * log(1/s) ≤ 2 * (1/s^(1/2) * 2) = 4 / √s
  set s := Real.sqrt δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hδ0
  have hs_sq : s ^ 2 = δ := Real.sq_sqrt (le_of_lt hδ0)
  have hs_lt : s < 1 / 100 := by
    have h1 : s ^ 2 < (1 / 100 : ℝ) ^ 2 := by rw [hs_sq]; linarith
    nlinarith
  have hlog_inv_s : Real.log (1 / s) ≤ 2 * (1 / Real.sqrt s) := by
    have hss_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos hss_pos)
    have hsq : (1 / Real.sqrt s) ^ 2 = 1 / s := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hs_pos)]
    have hlog2s : Real.log (1 / s) = 2 * Real.log (1 / Real.sqrt s) := by
      rw [← hsq, Real.log_pow]; ring
    linarith
  have hlog_neg_δ : -Real.log δ ≤ 4 / Real.sqrt s := by
    have h1 : -Real.log δ = 2 * Real.log (1 / s) := by
      rw [← hs_sq, Real.log_pow, Real.log_div one_ne_zero (ne_of_gt hs_pos), Real.log_one, zero_sub]
      ring
    have h2 : 2 * (2 * (1 / Real.sqrt s)) = 4 / Real.sqrt s := by ring
    linarith
  have hH_le : binaryEntropy δ ≤ 8 * δ / Real.sqrt s + 4 * δ := by
    unfold binaryEntropy
    rw [Real.logb, Real.logb]
    have hterm1 : -δ * (Real.log δ / Real.log 2) ≤ 8 * δ / Real.sqrt s := by
      have h1 : -δ * (Real.log δ / Real.log 2) = δ * (-Real.log δ) / Real.log 2 := by ring
      rw [h1]
      have hnum : δ * (-Real.log δ) ≤ δ * (4 / Real.sqrt s) :=
        mul_le_mul_of_nonneg_left hlog_neg_δ (le_of_lt hδ0)
      have hdiv : δ * (-Real.log δ) / Real.log 2 ≤ δ * (4 / Real.sqrt s) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hlog2_ge
      calc δ * (-Real.log δ) / Real.log 2
          ≤ δ * (4 / Real.sqrt s) / (1 / 2) := hdiv
        _ = 8 * δ / Real.sqrt s := by ring
    have hterm2 : -(1 - δ) * (Real.log (1 - δ) / Real.log 2) ≤ 4 * δ := by
      have h1 : -(1 - δ) * (Real.log (1 - δ) / Real.log 2) = (1 - δ) * (-Real.log (1 - δ)) / Real.log 2 := by ring
      rw [h1]
      have hnum : (1 - δ) * (-Real.log (1 - δ)) ≤ 1 * (2 * δ) := by
        have hpos_log : 0 ≤ -Real.log (1 - δ) := by
          have := Real.log_nonpos (le_of_lt h1mp_pos) (by linarith : 1 - δ ≤ 1)
          linarith
        exact mul_le_mul (by linarith) hlog1m hpos_log (by norm_num)
      have hdiv : (1 - δ) * (-Real.log (1 - δ)) / Real.log 2 ≤ (1 * (2 * δ)) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hlog2_ge
      linarith
    linarith
  -- Compare 2 * H_2(δ) ≤ 16 * s * √s + 8 * s^2 < 2 * s - 6 * s^2 ≤ 2 * √(2δ(1+2δ)) - 6δ
  have hss_lt : Real.sqrt s < 1 / 10 := by
    have h1 : (Real.sqrt s) ^ 2 < (1 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hs_pos)]; linarith
    have h2 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
    nlinarith
  have hδ_div_ss : δ / Real.sqrt s = s * Real.sqrt s := by
    have hss_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    rw [div_eq_iff (ne_of_gt hss_pos)]
    calc δ = s ^ 2 := hs_sq.symm
      _ = s * s := sq s
      _ = s * (Real.sqrt s * Real.sqrt s) := by rw [Real.mul_self_sqrt (le_of_lt hs_pos)]
      _ = s * Real.sqrt s * Real.sqrt s := by ring
  have hsqrt_ge : 2 * s ≤ 2 * Real.sqrt (2 * δ * (1 + 2 * δ)) := by
    have : s ≤ Real.sqrt (2 * δ * (1 + 2 * δ)) := by
      rw [show s = Real.sqrt δ from rfl]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hH_le' : binaryEntropy δ ≤ 8 * (s * Real.sqrt s) + 4 * δ := by
    calc binaryEntropy δ ≤ 8 * δ / Real.sqrt s + 4 * δ := hH_le
      _ = 8 * (δ / Real.sqrt s) + 4 * δ := by rw [mul_div_assoc]
      _ = 8 * (s * Real.sqrt s) + 4 * δ := by rw [hδ_div_ss]
  have h2H : 2 * binaryEntropy δ < 2 * s - 6 * δ := by
    have h1 : 16 * (s * Real.sqrt s) < 16 * (s * (1 / 10)) := by nlinarith
    have h2 : 14 * δ < 14 * (s * (1 / 100)) := by rw [← hs_sq]; nlinarith
    linarith
  linarith

end InfoTheory.PaperProofs.AffineDeletionRedundancy
