import Mathlib.LinearAlgebra.Dual.Lemmas
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32FullEndToEnd

/-!
# End-to-End Theorem 5, Part 4: General Iterated `2`-Sum Base Codes, Extended Golay `G₂₄`,
# and Arbitrary Constant-Branchwidth Exponents via Primal–Dual GV Codes

Closes the fourth sub-gap of P0-2 (Theorem 5, Part 4):
1. General iterated `2`-sum construction `iterCols g₀ t₀ φ₀ k` over an arbitrary binary linear
   base code `(g₀ : Fin n₀ → V₀, t₀ : V₀, φ₀ : V₀ →ₗ[ZMod 2] ZMod 2)`, proving:
   - constant branchwidth preservation (`series_iterCols_branchwidth_le`),
   - minimum recovery `d ≥ r * d₀_perp ^ k` (`series_iterCols_min_rec`),
   - single-step `BEC(p)` bound `≤ 2^{n₀} q^{d₀}` (`iterCols_becBlockProb_step`),
   - single-step `BSC(α)` Bhattacharyya bound `≤ 2^{n₀} Z^{d₀}` (`iterCols_bsc_bhatt_step`),
   - unified end-to-end `BEC(p)` + exact MAP-`BSC(α)` correlation + `Θ` scaling
     (`general_base_code_end_to_end`).
2. Explicit instantiation for the self-dual `[24, 12, 8]` extended binary Golay code `G₂₄`
   (`g24_end_to_end`): `bw ≤ 9`, `d ≥ t`, `BEC(p)` error `≤ η`, `BSC(α)` exact MAP correlation
   `≥ 1 - η`, and `m = Θ(t (ln t)^{ln(23/7)/ln 7})`.
3. Explicit instantiation for primal–dual Gilbert–Varshamov base codes (`gv_arbitrary_exponent_end_to_end`):
   for every `γ > 0`, there exist constant branchwidth `w(γ)` and thresholds `p₀, α₀ > 0`
   realized by series compositions of iterated `2`-sums of a fixed binary linear code achieving
   `d ≥ t`, `BEC(p)` error `≤ η` (`p < p₀`), `BSC(α)` exact MAP correlation `≥ 1 - η` (`α < α₀`),
   and `m ≤ C * t * (ln t)^γ`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

/-! ### 1. General Iterated `2`-Sum Construction `iterCols` -/

/-- Ground set of the `k`-fold iterated `2`-sum of an `n₀`-element base port (`|IterElem n₀ k| = n₀^k`). -/
abbrev IterElem (n₀ : ℕ) : ℕ → Type
  | 0 => Fin 1
  | k + 1 => Fin n₀ × IterElem n₀ k

instance IterElem.instFintype (n₀ : ℕ) : ∀ k, Fintype (IterElem n₀ k)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | k + 1 => letI := IterElem.instFintype n₀ k; inferInstanceAs (Fintype (Fin n₀ × IterElem n₀ k))

instance IterElem.instDecidableEq (n₀ : ℕ) : ∀ k, DecidableEq (IterElem n₀ k)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | k + 1 => letI := IterElem.instDecidableEq n₀ k; inferInstanceAs (DecidableEq (Fin n₀ × IterElem n₀ k))

instance IterElem.instNonempty {n₀ : ℕ} [NeZero n₀] : ∀ k, Nonempty (IterElem n₀ k)
  | 0 => ⟨(0 : Fin 1)⟩
  | k + 1 => letI := IterElem.instNonempty (n₀ := n₀) k; ⟨(0, (IterElem.instNonempty (n₀ := n₀) k).some)⟩

lemma IterElem_card (n₀ k : ℕ) : Fintype.card (IterElem n₀ k) = n₀ ^ k := by
  induction k with
  | zero => exact Fintype.card_fin 1
  | succ k ih =>
    change Fintype.card (Fin n₀ × IterElem n₀ k) = n₀ ^ (k + 1)
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

/-- Ambient `ZMod 2`-vector space of the `k`-fold iterated `2`-sum of a base port in `V₀`. -/
abbrev IterVec (n₀ : ℕ) (V₀ : Type) : ℕ → Type
  | 0 => ZMod 2
  | k + 1 => V₀ × (Fin n₀ → IterVec n₀ V₀ k)

instance IterVec.instAddCommGroup (n₀ : ℕ) (V₀ : Type) [AddCommGroup V₀] : ∀ k, AddCommGroup (IterVec n₀ V₀ k)
  | 0 => inferInstanceAs (AddCommGroup (ZMod 2))
  | k + 1 => letI := IterVec.instAddCommGroup n₀ V₀ k; inferInstanceAs (AddCommGroup (V₀ × (Fin n₀ → IterVec n₀ V₀ k)))

instance IterVec.instModule (n₀ : ℕ) (V₀ : Type) [AddCommGroup V₀] [Module (ZMod 2) V₀] :
    ∀ k, Module (ZMod 2) (IterVec n₀ V₀ k)
  | 0 => inferInstanceAs (Module (ZMod 2) (ZMod 2))
  | k + 1 =>
    letI := IterVec.instAddCommGroup n₀ V₀ k
    letI := IterVec.instModule n₀ V₀ k
    inferInstanceAs (Module (ZMod 2) (V₀ × (Fin n₀ → IterVec n₀ V₀ k)))

instance IterVec.instFinite (n₀ : ℕ) (V₀ : Type) [AddCommGroup V₀] [Module (ZMod 2) V₀]
    [Module.Finite (ZMod 2) V₀] : ∀ k, Module.Finite (ZMod 2) (IterVec n₀ V₀ k)
  | 0 => inferInstanceAs (Module.Finite (ZMod 2) (ZMod 2))
  | k + 1 =>
    letI := IterVec.instAddCommGroup n₀ V₀ k
    letI := IterVec.instModule n₀ V₀ k
    letI := IterVec.instFinite n₀ V₀ k
    inferInstanceAs (Module.Finite (ZMod 2) (V₀ × (Fin n₀ → IterVec n₀ V₀ k)))

instance IterVec.instFintype (n₀ : ℕ) (V₀ : Type) [Fintype V₀] : ∀ k, Fintype (IterVec n₀ V₀ k)
  | 0 => inferInstanceAs (Fintype (ZMod 2))
  | k + 1 => letI := IterVec.instFintype n₀ V₀ k; inferInstanceAs (Fintype (V₀ × (Fin n₀ → IterVec n₀ V₀ k)))

/-- Marked target vector of the `k`-fold iterated `2`-sum. -/
def iterTarget (n₀ : ℕ) {V₀ : Type} [AddCommGroup V₀] (t₀ : V₀) : ∀ k, IterVec n₀ V₀ k
  | 0 => (1 : ZMod 2)
  | k + 1 => (t₀, 0)

lemma iterTarget_ne_zero (n₀ : ℕ) {V₀ : Type} [AddCommGroup V₀] {t₀ : V₀} (ht₀ : t₀ ≠ 0) :
    ∀ k, iterTarget n₀ t₀ k ≠ 0
  | 0 => show (1 : ZMod 2) ≠ 0 from one_ne_zero
  | k + 1 => fun h => ht₀ (Prod.mk.inj h).1

/-- Linear functional `φ_k : IterVec n₀ V₀ k →ₗ[ZMod 2] ZMod 2` with `φ_k (iterTarget n₀ t₀ k) = 1`. -/
def iterPhi (n₀ : ℕ) {V₀ : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀]
    (φ₀ : V₀ →ₗ[ZMod 2] ZMod 2) : ∀ k, IterVec n₀ V₀ k →ₗ[ZMod 2] ZMod 2
  | 0 => LinearMap.id
  | k + 1 =>
    letI := IterVec.instAddCommGroup n₀ V₀ k
    letI := IterVec.instModule n₀ V₀ k
    φ₀.comp (LinearMap.fst (ZMod 2) V₀ (Fin n₀ → IterVec n₀ V₀ k))

lemma iterPhi_target (n₀ : ℕ) {V₀ : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀]
    {t₀ : V₀} {φ₀ : V₀ →ₗ[ZMod 2] ZMod 2} (hφ₀ : φ₀ t₀ = 1) :
    ∀ k, iterPhi n₀ φ₀ k (iterTarget n₀ t₀ k) = 1
  | 0 => rfl
  | _ + 1 => hφ₀

/-- Column representation of the `k`-fold iterated `2`-sum of `(g₀, t₀, φ₀)`. -/
def iterCols {n₀ : ℕ} {V₀ : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀]
    (g₀ : Fin n₀ → V₀) (t₀ : V₀) (φ₀ : V₀ →ₗ[ZMod 2] ZMod 2) :
    ∀ k, IterElem n₀ k → IterVec n₀ V₀ k
  | 0 => fun _ => (1 : ZMod 2)
  | k + 1 => fullSubstCols g₀ (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k) (iterPhi n₀ φ₀ k)

/-- Minimum recovery length and recovery existence for `iterCols`. -/
theorem iterCols_min_rec {n₀ d₀_perp : ℕ} {V₀ : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀]
    (g₀ : Fin n₀ → V₀) (t₀ : V₀) (φ₀ : V₀ →ₗ[ZMod 2] ZMod 2) (hφ₀ : φ₀ t₀ = 1)
    (hrec_lb : ∀ R : Finset (Fin n₀), ∑ a ∈ R, g₀ a = t₀ → d₀_perp ≤ R.card)
    (hrec_ex : ∃ R : Finset (Fin n₀), ∑ a ∈ R, g₀ a = t₀) :
    ∀ k, (∀ R : Finset (IterElem n₀ k), ∑ j ∈ R, iterCols g₀ t₀ φ₀ k j = iterTarget n₀ t₀ k → d₀_perp ^ k ≤ R.card) ∧
         (∃ R : Finset (IterElem n₀ k), ∑ j ∈ R, iterCols g₀ t₀ φ₀ k j = iterTarget n₀ t₀ k) := by
  obtain ⟨R₁, hR₁⟩ := hrec_ex
  intro k
  induction k with
  | zero =>
    refine ⟨fun R hR => ?_, ⟨{0}, by simp [iterCols, iterTarget]⟩⟩
    by_contra hlt
    rw [pow_zero] at hlt
    have h0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0; simp [iterTarget] at hR
  | succ k ih =>
    rcases ih with ⟨ih_lb, ⟨R₀, hR₀⟩⟩
    refine ⟨fun R hR => ?_, ?_⟩
    · rw [iterCols, iterTarget, fullSubstCols_recovery_iff g₀ t₀ (iterCols g₀ t₀ φ₀ k)
        (iterTarget n₀ t₀ k) (iterPhi n₀ φ₀ k) (iterPhi_target n₀ hφ₀ k)] at hR
      rcases hR with ⟨h1, h2⟩
      let S₁ : Finset (Fin n₀) := Finset.univ.filter (fun a =>
        (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ R), iterPhi n₀ φ₀ k (iterCols g₀ t₀ φ₀ k j)) = 1)
      have hS₁_rec : ∑ a ∈ S₁, g₀ a = t₀ := by
        rw [← h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases zmod2_zero_or_one (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ R),
          iterPhi n₀ φ₀ k (iterCols g₀ t₀ φ₀ k j)) with h0 | h0 <;> simp [h0]
      have hS₁_card : d₀_perp ≤ S₁.card := hrec_lb S₁ hS₁_rec
      have hcard_R : R.card = ∑ a : Fin n₀, (Finset.univ.filter (fun j : IterElem n₀ k => (a, j) ∈ R)).card := by
        have hpart : R = Finset.univ.biUnion (fun a : Fin n₀ =>
            (Finset.univ.filter (fun j : IterElem n₀ k => (a, j) ∈ R)).image (fun j => (a, j))) := by
          ext ⟨a, j⟩; simp
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p hpa hpb
          rcases Finset.mem_image.mp hpa with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hpb with ⟨_, _, hEq⟩
          exact hab (Prod.mk.inj hEq).1.symm
      have hge : ∑ a ∈ S₁, d₀_perp ^ k ≤ R.card := by
        rw [hcard_R]
        calc ∑ a ∈ S₁, d₀_perp ^ k
            ≤ ∑ a ∈ S₁, (Finset.univ.filter (fun j : IterElem n₀ k => (a, j) ∈ R)).card := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha1 := (Finset.mem_filter.mp ha).2
              have hrec_a := h2 a; dsimp only at hrec_a; rw [ha1, one_smul] at hrec_a
              exact ih_lb _ hrec_a
          _ ≤ ∑ a : Fin n₀, (Finset.univ.filter (fun j : IterElem n₀ k => (a, j) ∈ R)).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [Finset.sum_const, smul_eq_mul] at hge
      calc d₀_perp ^ (k + 1) = d₀_perp * d₀_perp ^ k := by ring
        _ ≤ S₁.card * d₀_perp ^ k := Nat.mul_le_mul_right _ hS₁_card
        _ ≤ R.card := hge
    · refine ⟨R₁ ×ˢ R₀, ?_⟩
      rw [iterCols, iterTarget, fullSubstCols_recovery_iff g₀ t₀ (iterCols g₀ t₀ φ₀ k)
        (iterTarget n₀ t₀ k) (iterPhi n₀ φ₀ k) (iterPhi_target n₀ hφ₀ k)]
      have hslice : ∀ a : Fin n₀, Finset.univ.filter (fun j : IterElem n₀ k => (a, j) ∈ R₁ ×ˢ R₀) =
          if a ∈ R₁ then R₀ else ∅ := fun a => by ext j; by_cases ha : a ∈ R₁ <;> simp [ha]
      have hc : ∀ a : Fin n₀, (∑ j ∈ Finset.univ.filter (fun j : IterElem n₀ k => (a, j) ∈ R₁ ×ˢ R₀),
          iterPhi n₀ φ₀ k (iterCols g₀ t₀ φ₀ k j)) = if a ∈ R₁ then 1 else 0 := fun a => by
        rw [hslice a]; split_ifs with ha
        · rw [← map_sum, hR₀, iterPhi_target n₀ hφ₀ k]
        · simp
      dsimp only; constructor
      · simp_rw [hc]
        have hf : Finset.univ.filter (fun a : Fin n₀ => a ∈ R₁) = R₁ := by ext a; simp
        have hsum_ite : ∑ a : Fin n₀, (if a ∈ R₁ then (1 : ZMod 2) else 0) • g₀ a = ∑ a ∈ R₁, g₀ a := by
          rw [← hf, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ R₁ <;> simp [ha]
        rw [hsum_ite, hR₁]
      · intro a; rw [hc a, hslice a]; split_ifs with ha
        · rw [one_smul]; exact hR₀
        · simp

/-- Constant branchwidth preservation for `iterCols` and `seriesCols r (iterCols ...)`. -/
theorem series_iterCols_branchwidth_le {n₀ w r k : ℕ} [NeZero n₀] (hw : 2 ≤ w) (hr : 1 ≤ r) (hk : 1 ≤ k)
    {V₀ : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀] [Module.Finite (ZMod 2) V₀]
    (g₀ : Fin n₀ → V₀) (t₀ : V₀) (φ₀ : V₀ →ₗ[ZMod 2] ZMod 2) (hφ₀ : φ₀ t₀ = 1)
    (hg₀_noloop : ∀ a : Fin n₀, g₀ a ≠ 0)
    (hg₀_nocoloop : ∀ a : Fin n₀, g₀ a ∈ Submodule.span (ZMod 2)
      (extCols g₀ t₀ '' ((Finset.univ.erase (some a) : Finset (Option (Fin n₀))) : Set (Option (Fin n₀)))))
    (hrec_ex : ∃ R : Finset (Fin n₀), ∑ a ∈ R, g₀ a = t₀)
    (hbw₀ : HasBranchwidthLe (extCols g₀ t₀) w) :
    HasBranchwidthLe (extCols (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k)) w := by
  have hbw_iter : ∀ m, 1 ≤ m → HasBranchwidthLe (extCols (iterCols g₀ t₀ φ₀ m) (iterTarget n₀ t₀ m)) w := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction m' with
    | zero =>
      have hbw0 : HasBranchwidthLe (extCols (iterCols g₀ t₀ φ₀ 0) (iterTarget n₀ t₀ 0)) 2 := by
        obtain ⟨T, hTl, hTd⟩ := exists_caterpillar (Finset.univ : Finset (Option (IterElem n₀ 0))) ⟨none, Finset.mem_univ _⟩
        refine ⟨T, ⟨hTl, hTd⟩, fun A _ => ?_⟩
        have h1 := matroidConn_le_rank (extCols (iterCols g₀ t₀ φ₀ 0) (iterTarget n₀ t₀ 0)) A
        have h2 : matroidRank (extCols (iterCols g₀ t₀ φ₀ 0) (iterTarget n₀ t₀ 0)) Finset.univ ≤ 1 := by
          unfold matroidRank
          calc Module.finrank (ZMod 2) _ ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
            _ = 1 := Module.finrank_self (ZMod 2)
        omega
      have ht0 : iterTarget n₀ t₀ 0 ∈ Submodule.span (ZMod 2)
          (iterCols g₀ t₀ φ₀ 0 '' ((Finset.univ : Finset (IterElem n₀ 0)) : Set (IterElem n₀ 0))) :=
        Submodule.subset_span ⟨0, Finset.mem_univ _, rfl⟩
      have hres := fullSubst_branchwidth_le g₀ t₀ (iterCols g₀ t₀ φ₀ 0) (iterTarget n₀ t₀ 0)
        (iterPhi n₀ φ₀ 0) (iterPhi_target n₀ hφ₀ 0) hg₀_noloop hg₀_nocoloop ht0 hbw₀ hbw0
      rwa [max_eq_left hw] at hres
    | succ m ih =>
      obtain ⟨_, ⟨R, hR⟩⟩ := iterCols_min_rec (d₀_perp := 0) g₀ t₀ φ₀ hφ₀ (fun _ _ => Nat.zero_le _) hrec_ex (m + 1)
      have htm : iterTarget n₀ t₀ (m + 1) ∈ Submodule.span (ZMod 2)
          (iterCols g₀ t₀ φ₀ (m + 1) '' ((Finset.univ : Finset (IterElem n₀ (m + 1))) : Set (IterElem n₀ (m + 1)))) := by
        rw [← hR]; exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩
      have hres := fullSubst_branchwidth_le g₀ t₀ (iterCols g₀ t₀ φ₀ (m + 1)) (iterTarget n₀ t₀ (m + 1))
        (iterPhi n₀ φ₀ (m + 1)) (iterPhi_target n₀ hφ₀ (m + 1)) hg₀_noloop hg₀_nocoloop htm hbw₀ (ih (by omega))
      rwa [max_self] at hres
  obtain ⟨_, ⟨Rk, hRk⟩⟩ := iterCols_min_rec (d₀_perp := 0) g₀ t₀ φ₀ hφ₀ (fun _ _ => Nat.zero_le _) hrec_ex k
  have htk : iterTarget n₀ t₀ k ∈ Submodule.span (ZMod 2)
      (iterCols g₀ t₀ φ₀ k '' ((Finset.univ : Finset (IterElem n₀ k)) : Set (IterElem n₀ k))) := by
    rw [← hRk]; exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩
  have hres := series_branchwidth_le r hr (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k)
    (iterPhi n₀ φ₀ k) (iterPhi_target n₀ hφ₀ k) htk (hbw_iter k hk)
  rwa [max_eq_right hw] at hres

/-- Base case `k = 0` for `BEC(p)` blocking probability on `iterCols`. -/
lemma iterCols_becBlockProb_zero {n₀ : ℕ} {V₀ : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀]
    (g₀ : Fin n₀ → V₀) (t₀ : V₀) (φ₀ : V₀ →ₗ[ZMod 2] ZMod 2) (p : ℝ) :
    becBlockProb (iterCols g₀ t₀ φ₀ 0) (iterTarget n₀ t₀ 0) p = p := by
  exact L7_becBlockProb_eq 0 p

/-- Single-step `BEC(p)` contraction for `iterCols`: `q_{k+1} ≤ 2^{n₀} * q_k^{d₀}`. -/
theorem iterCols_becBlockProb_step {n₀ d₀ : ℕ} {V₀ : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀]
    (g₀ : Fin n₀ → V₀) (t₀ : V₀) (φ₀ : V₀ →ₗ[ZMod 2] ZMod 2) (hφ₀ : φ₀ t₀ = 1)
    (hblk_lb : ∀ B : Finset (Fin n₀), (linPortClutter g₀ t₀).isBlk B → d₀ ≤ B.card)
    (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    becBlockProb (iterCols g₀ t₀ φ₀ (k + 1)) (iterTarget n₀ t₀ (k + 1)) p ≤
      (2 : ℝ) ^ n₀ * (becBlockProb (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k) p) ^ d₀ := by
  set q := becBlockProb (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k) p
  have hprob_sum1 : ∑ B : Finset (IterElem n₀ k),
      p ^ B.card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - B.card) = 1 := by
    have h1 : ∀ B : Finset (IterElem n₀ k),
        p ^ B.card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - B.card) =
        ∏ j : IterElem n₀ k, if j ∈ B then p else (1 - p) := fun B => by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hf1 : Finset.univ.filter (fun j : IterElem n₀ k => j ∈ B) = B := by ext j; simp
      have hf2 : Finset.univ.filter (fun j : IterElem n₀ k => j ∉ B) = Finset.univ \ B := by ext j; simp
      rw [hf1, hf2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    simp_rw [h1]
    let eB : (IterElem n₀ k → Bool) ≃ Finset (IterElem n₀ k) :=
      { toFun := fun b => Finset.univ.filter (fun j => b j = true)
        invFun := fun B j => decide (j ∈ B)
        left_inv := fun b => by funext j; simp
        right_inv := fun B => by ext j; simp }
    rw [← Equiv.sum_comp eB]
    have h2 : ∀ b : IterElem n₀ k → Bool,
        (∏ j : IterElem n₀ k, if j ∈ eB b then p else 1 - p) = ∏ j : IterElem n₀ k, if b j then p else 1 - p :=
      fun b => Finset.prod_congr rfl fun j _ => by simp [eB]
    simp_rw [h2, ← Fintype.prod_sum (fun (_ : IterElem n₀ k) (b : Bool) => if b then p else 1 - p)]; simp
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun B _ =>
    mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
  have hq1 : q ≤ 1 := by
    rw [← hprob_sum1]; refine Finset.sum_le_sum fun B _ => ?_
    have hnn : 0 ≤ p ^ B.card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - B.card) :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
    split_ifs <;> linarith
  -- Exact identity: becBlockProb (k+1) p = ∑ E : Finset (Fin n₀), (if isBlk E then 1 else 0) * q^|E| * (1-q)^(n₀ - |E|)
  let e : (Fin n₀ → Finset (IterElem n₀ k)) ≃ Finset (Fin n₀ × IterElem n₀ k) :=
    { toFun := fun f => Finset.univ.biUnion (fun a => (f a).image (fun j => (a, j)))
      invFun := fun B a => Finset.univ.filter (fun j => (a, j) ∈ B)
      left_inv := fun f => by funext a; ext j; simp
      right_inv := fun B => by ext ⟨a, j⟩; simp }
  have hcard_e : ∀ f : Fin n₀ → Finset (IterElem n₀ k), (e f).card = ∑ a : Fin n₀, (f a).card := fun f => by
    dsimp [e]; rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hab (Prod.mk.inj hEq).1.symm
  have hwt_prod : ∀ f : Fin n₀ → Finset (IterElem n₀ k),
      p ^ (e f).card * (1 - p) ^ (Fintype.card (IterElem n₀ (k + 1)) - (e f).card) =
      ∏ a : Fin n₀, (p ^ (f a).card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - (f a).card)) := fun f => by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hcard_e f]
    congr 2
    have hcard_tot : Fintype.card (IterElem n₀ (k + 1)) = ∑ _a : Fin n₀, Fintype.card (IterElem n₀ k) := by
      rw [IterElem_card n₀ (k + 1), Finset.sum_const, Finset.card_univ, Fintype.card_fin, IterElem_card n₀ k, smul_eq_mul, pow_succ']
    rw [hcard_tot]
    have hle : ∀ a : Fin n₀, (f a).card ≤ Fintype.card (IterElem n₀ k) := fun a => Finset.card_le_univ _
    zify [Finset.sum_le_sum (fun a _ => hle a), hle]; rw [Finset.sum_sub_distrib]
  let act (f : Fin n₀ → Finset (IterElem n₀ k)) : Finset (Fin n₀) :=
    Finset.univ.filter (fun a => (linPortClutter (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k)).isBlk (f a))
  have hblk_e : ∀ f : Fin n₀ → Finset (IterElem n₀ k),
      (linPortClutter (iterCols g₀ t₀ φ₀ (k + 1)) (iterTarget n₀ t₀ (k + 1))).isBlk (e f) ↔
      (linPortClutter g₀ t₀).isBlk (act f) := fun f => by
    change (¬ ∃ R ⊆ Finset.univ \ e f, ∑ r ∈ R, iterCols g₀ t₀ φ₀ (k + 1) r = iterTarget n₀ t₀ (k + 1)) ↔ _
    rw [iterCols, iterTarget, fullSubstCols_blocker_iff g₀ t₀ (iterCols g₀ t₀ φ₀ k)
      (iterTarget n₀ t₀ k) (iterPhi n₀ φ₀ k) (iterPhi_target n₀ hφ₀ k)]
    have hslice : ∀ a : Fin n₀, Finset.univ.filter (fun j : IterElem n₀ k => (a, j) ∈ e f) = f a :=
      fun a => by ext j; simp [e]
    simp_rw [hslice]
    constructor
    · rintro h ⟨R₁, hR₁, hsum⟩; apply h; refine ⟨R₁, fun a ha => ?_, hsum⟩
      have := hR₁ ha; simpa [act, linPortClutter] using this
    · rintro h ⟨R₁, hR₁, hsum⟩; apply h; refine ⟨R₁, fun a ha => ?_, hsum⟩
      have := hR₁ ha; simpa [act, linPortClutter] using this
  have hexact : becBlockProb (iterCols g₀ t₀ φ₀ (k + 1)) (iterTarget n₀ t₀ (k + 1)) p =
      ∑ E : Finset (Fin n₀),
        (if (linPortClutter g₀ t₀).isBlk E then (1 : ℝ) else 0) * (q ^ E.card * (1 - q) ^ (n₀ - E.card)) := by
    unfold becBlockProb
    rw [← Equiv.sum_comp e, ← Finset.sum_fiberwise (s := Finset.univ) (g := act)]
    refine Finset.sum_congr rfl fun E _ => ?_
    have hinner : ∑ f ∈ Finset.univ.filter (fun f => act f = E),
        (if (linPortClutter (iterCols g₀ t₀ φ₀ (k + 1)) (iterTarget n₀ t₀ (k + 1))).isBlk (e f) then (1 : ℝ) else 0) *
          (p ^ (e f).card * (1 - p) ^ (Fintype.card (IterElem n₀ (k + 1)) - (e f).card)) =
        (if (linPortClutter g₀ t₀).isBlk E then (1 : ℝ) else 0) *
          ∑ f ∈ Finset.univ.filter (fun f => act f = E),
            ∏ a : Fin n₀, (p ^ (f a).card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - (f a).card)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf => ?_
      rw [hwt_prod f]; congr 1
      have hact : act f = E := (Finset.mem_filter.mp hf).2
      have hiff := hblk_e f; rw [hact] at hiff
      by_cases h1 : (linPortClutter (iterCols g₀ t₀ φ₀ (k + 1)) (iterTarget n₀ t₀ (k + 1))).isBlk (e f)
      · simp [h1, hiff.mp h1]
      · have h2 : ¬ (linPortClutter g₀ t₀).isBlk E := fun h => h1 (hiff.mpr h)
        simp [h1, h2]
    refine Eq.trans hinner ?_; congr 1
    have hfact : ∑ f ∈ Finset.univ.filter (fun f : Fin n₀ → Finset (IterElem n₀ k) => act f = E),
        ∏ a : Fin n₀, (p ^ (f a).card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - (f a).card)) =
        ∏ a : Fin n₀, (if a ∈ E then q else 1 - q) := by
      have hcond : ∀ f : Fin n₀ → Finset (IterElem n₀ k),
          (if act f = E then ∏ a : Fin n₀, (p ^ (f a).card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - (f a).card)) else 0) =
          ∏ a : Fin n₀, (if ((linPortClutter (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k)).isBlk (f a) ↔ a ∈ E)
            then p ^ (f a).card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - (f a).card) else 0) := fun f => by
        by_cases hE : act f = E
        · rw [if_pos hE]; refine Finset.prod_congr rfl fun a _ => ?_
          have ha : (linPortClutter (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k)).isBlk (f a) ↔ a ∈ E := by
            rw [← hE]; simp [act]
          simp [ha]
        · rw [if_neg hE]; symm
          have hex : ∃ a : Fin n₀, ¬ ((linPortClutter (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k)).isBlk (f a) ↔ a ∈ E) := by
            by_contra hall; push Not at hall; apply hE; ext a; simp [act, hall a]
          obtain ⟨a, ha⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
      rw [Finset.sum_filter]; simp_rw [hcond]
      rw [← Fintype.prod_sum (fun (a : Fin n₀) (B : Finset (IterElem n₀ k)) =>
        if ((linPortClutter (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k)).isBlk B ↔ a ∈ E)
        then p ^ B.card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - B.card) else 0)]
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : a ∈ E
      · simp only [ha, iff_true, ↓reduceIte, q, becBlockProb]
        refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
      · simp only [ha, iff_false, ↓reduceIte, q, becBlockProb]
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun B : Finset (IterElem n₀ k) => (linPortClutter (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k)).isBlk B)
          (f := fun B => p ^ B.card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - B.card))
        rw [hprob_sum1] at hsplit
        have hpos_sum : ∑ B : Finset (IterElem n₀ k),
            (if (linPortClutter (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k)).isBlk B then (1 : ℝ) else 0) *
              (p ^ B.card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - B.card)) =
            ∑ B ∈ Finset.univ.filter (fun B => (linPortClutter (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k)).isBlk B),
              p ^ B.card * (1 - p) ^ (Fintype.card (IterElem n₀ k) - B.card) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
        rw [hpos_sum, ← Finset.sum_filter]; linarith
    rw [hfact, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hf1 : Finset.univ.filter (fun a : Fin n₀ => a ∈ E) = E := by ext a; simp
    have hf2 : Finset.univ.filter (fun a : Fin n₀ => a ∉ E) = Finset.univ \ E := by ext a; simp
    rw [hf1, hf2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hexact]
  calc ∑ E : Finset (Fin n₀),
        (if (linPortClutter g₀ t₀).isBlk E then (1 : ℝ) else 0) * (q ^ E.card * (1 - q) ^ (n₀ - E.card))
      ≤ ∑ _E : Finset (Fin n₀), q ^ d₀ := Finset.sum_le_sum fun E _ => by
        split_ifs with hE
        · rw [one_mul]
          calc q ^ E.card * (1 - q) ^ (n₀ - E.card)
              ≤ q ^ E.card * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) (pow_nonneg hq0 _)
            _ = q ^ E.card := mul_one _
            _ ≤ q ^ d₀ := pow_le_pow_of_le_one hq0 hq1 (hblk_lb E hE)
        · rw [zero_mul]; exact pow_nonneg hq0 _
    _ = ((Finset.univ : Finset (Finset (Fin n₀))).card : ℝ) * q ^ d₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ n₀ * q ^ d₀ := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow]; norm_num

/-- Base case `k = 0` for `BSC(α)` Bhattacharyya parameter on `iterCols`. -/
lemma iterCols_bsc_bhatt_zero {n₀ : ℕ} {V₀ : Type} [Fintype V₀] [AddCommGroup V₀] [Module (ZMod 2) V₀]
    (g₀ : Fin n₀ → V₀) (t₀ : V₀) (φ₀ : V₀ →ₗ[ZMod 2] ZMod 2) (ht₀ : t₀ ≠ 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (linViewBMS (iterCols g₀ t₀ φ₀ 0) (iterTarget n₀ t₀ 0) α hα0 hα1 (iterTarget_ne_zero n₀ ht₀ 0)).bhatt =
      2 * Real.sqrt (α * (1 - α)) :=
  linViewBMS_L7_bhatt_zero hα0 hα1

/-! ### 2. Unified End-to-End Theorem for Arbitrary Base Codes (Theorem 5, Part 4 Core) -/

set_option maxHeartbeats 800000 in
/-- **General Constant-Branchwidth Iterated-`2`-Sum End-to-End Theorem:**
For any binary linear base port `(g₀ : Fin n₀ → V₀, t₀ : V₀, φ₀ : V₀ →ₗ[ZMod 2] ZMod 2)` with
`φ₀ t₀ = 1`, `2 ≤ d₀`, `2 ≤ d₀_perp ≤ n₀`, `2 ≤ w`, no loops/coloops, `bw(g₀, t₀) ≤ w`,
minimum recovery `≥ d₀_perp` (and some recovery), and minimum blocker `≥ d₀`:
for threshold `p₀ = 2^{-n₀/(d₀ - 1)}`, any `p ∈ [0, p₀)`, any `α ∈ [0, 1/2)` with
`2√(α(1-α)) < p₀`, and any `η ∈ (0, 1)`, there exist `c, C > 0` such that for every `t ≥ 2`,
there exist `r, k ≥ 1` such that `M := seriesCols r (iterCols g₀ t₀ φ₀ k)` has:
1. `bw(M) ≤ w`,
2. minimum recovery `≥ t`,
3. `BEC(p)` blocking probability `≤ η`,
4. `BSC(α)` exact MAP mean signed target correlation `≥ 1 - η`,
5. length `m = r * n₀^k` satisfying `c * t * (ln t)^γ ≤ m ≤ C * t * (ln t)^γ`
   with `γ = ln(n₀ / d₀_perp) / ln d₀`. -/
theorem general_base_code_end_to_end {n₀ d₀ d₀_perp w : ℕ} [NeZero n₀]
    (hd₀ : 2 ≤ d₀) (hd₀_perp : 2 ≤ d₀_perp) (hd_ord : d₀_perp ≤ d₀) (hle : d₀_perp ≤ n₀) (hw : 2 ≤ w)
    {V₀ : Type} [Fintype V₀] [AddCommGroup V₀] [Module (ZMod 2) V₀] [Module.Finite (ZMod 2) V₀]
    (g₀ : Fin n₀ → V₀) (t₀ : V₀) (φ₀ : V₀ →ₗ[ZMod 2] ZMod 2) (hφ₀ : φ₀ t₀ = 1)
    (hg₀_noloop : ∀ a : Fin n₀, g₀ a ≠ 0)
    (hg₀_nocoloop : ∀ a : Fin n₀, g₀ a ∈ Submodule.span (ZMod 2)
      (extCols g₀ t₀ '' ((Finset.univ.erase (some a) : Finset (Option (Fin n₀))) : Set (Option (Fin n₀)))))
    (hrec_lb : ∀ R : Finset (Fin n₀), ∑ a ∈ R, g₀ a = t₀ → d₀_perp ≤ R.card)
    (hrec_ex : ∃ R : Finset (Fin n₀), ∑ a ∈ R, g₀ a = t₀)
    (hblk_lb : ∀ B : Finset (Fin n₀), (linPortClutter g₀ t₀).isBlk B → d₀ ≤ B.card)
    (hbw₀ : HasBranchwidthLe (extCols g₀ t₀) w)
    {p α η : ℝ} (hp0 : 0 ≤ p) (hp_thr : p < (2 : ℝ) ^ (-((n₀ : ℝ) / ((d₀ : ℝ) - 1))))
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hZ_thr : 2 * Real.sqrt (α * (1 - α)) < (2 : ℝ) ^ (-((n₀ : ℝ) / ((d₀ : ℝ) - 1))))
    (hη0 : 0 < η) (hη1 : η < 1) :
    let γ := Real.log ((n₀ : ℝ) / (d₀_perp : ℝ)) / Real.log (d₀ : ℝ)
    ∃ c > 0, ∃ C > 0, ∀ t : ℕ, 2 ≤ t →
      ∃ r k : ℕ, 1 ≤ r ∧ 1 ≤ k ∧
        HasBranchwidthLe (extCols (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k)) w ∧
        (∀ R : Finset (Fin r × IterElem n₀ k),
          ∑ q ∈ R, seriesCols r (iterCols g₀ t₀ φ₀ k) q = (fun _ => iterTarget n₀ t₀ k) → t ≤ R.card) ∧
        becBlockProb (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) p ≤ η ∧
        (∃ htr : (fun _ : Fin r => iterTarget n₀ t₀ k) ≠ 0,
          1 - η ≤ linViewCorr (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) α
            (linViewMapDec (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) α hα0 (by linarith) htr)) ∧
        c * (t : ℝ) * (Real.log (t : ℝ)) ^ γ ≤ ((r * n₀ ^ k : ℕ) : ℝ) ∧
        ((r * n₀ ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by
  intro γ
  have ht₀ : t₀ ≠ 0 := fun h => by rw [h, map_zero] at hφ₀; exact zero_ne_one hφ₀
  have hd0_r : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
  have hd0p_r : (2 : ℝ) ≤ (d₀_perp : ℝ) := by exact_mod_cast hd₀_perp
  have hn0_r : (d₀_perp : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hle
  have hlogd0_pos : 0 < Real.log (d₀ : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hγ_nn : 0 ≤ γ := div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hn0_r)) hlogd0_pos.le
  set cbase : ℝ := (2 : ℝ) ^ ((n₀ : ℝ) / ((d₀ : ℝ) - 1))
  have hcbase_ge1 : 1 ≤ cbase := Real.one_le_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg _) (by linarith))
  have hcbase_pos : 0 < cbase := lt_of_lt_of_le zero_lt_one hcbase_ge1
  have hinv_cbase : cbase⁻¹ = (2 : ℝ) ^ (-((n₀ : ℝ) / ((d₀ : ℝ) - 1))) := (Real.rpow_neg (by norm_num) _).symm
  set Z₀ : ℝ := 2 * Real.sqrt (α * (1 - α))
  have hZ0_nn : 0 ≤ Z₀ := by dsimp [Z₀]; positivity
  set ρ : ℝ := max (1 / 2) (max (cbase * p) (cbase * Z₀))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)
  have hcp_lt1 : cbase * p < 1 := by
    rw [← lt_div_iff₀' hcbase_pos, one_div, hinv_cbase]; exact hp_thr
  have hcZ_lt1 : cbase * Z₀ < 1 := by
    rw [← lt_div_iff₀' hcbase_pos, one_div, hinv_cbase]; exact hZ_thr
  have hρ_lt1 : ρ < 1 := max_lt (by norm_num) (max_lt hcp_lt1 hcZ_lt1)
  have hp_lt1 : p < 1 := lt_of_lt_of_le hp_thr (by rw [← hinv_cbase]; exact inv_le_one_of_one_le₀ hcbase_ge1)
  have hlogρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [one_lt_div hρ_pos]; exact hρ_lt1)
  have hlogη_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
  set K : ℝ := (1 + Real.log (1 / η) / Real.log (1 / ρ)) / Real.log 2 + 1 / Real.log (1 / ρ)
  have hK_pos : 0 < K :=
    add_pos (div_pos (by linarith [div_nonneg hlogη_nn hlogρ_pos.le]) hlog2_pos) (div_pos one_pos hlogρ_pos)
  let c : ℝ := (1 / Real.log (1 / ρ)) ^ γ
  let C : ℝ := (1 + (d₀ : ℝ) * K) * ((d₀ : ℝ) * K) ^ γ
  refine ⟨c, by dsimp [c]; exact Real.rpow_pos_of_pos (div_pos one_pos hlogρ_pos) _,
          C, by dsimp [C]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  set L : ℝ := Real.log ((t : ℝ) / η) / Real.log (1 / ρ)
  have h1_lt_tη : 1 < (t : ℝ) / η := by rw [one_lt_div hη0]; linarith [show (2 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
  have hL_pos : 0 < L := div_pos (Real.log_pos h1_lt_tη) hlogρ_pos
  set k : ℕ := max 1 (Nat.ceil (Real.log (max 1 L) / Real.log (d₀ : ℝ)))
  set r : ℕ := (t + d₀_perp ^ k - 1) / d₀_perp ^ k
  have hk1 : 1 ≤ k := le_max_left _ _
  have hdk_pos : 1 ≤ d₀_perp ^ k := Nat.one_le_pow k d₀_perp (by omega)
  have hr1 : 1 ≤ r := Nat.div_pos (by omega) hdk_pos
  have hd_ge : t ≤ r * d₀_perp ^ k := by
    have hdiv := Nat.div_add_mod (t + d₀_perp ^ k - 1) (d₀_perp ^ k)
    have hmod := Nat.mod_lt (t + d₀_perp ^ k - 1) (show 0 < d₀_perp ^ k by omega)
    have hcomm : r * d₀_perp ^ k = d₀_perp ^ k * ((t + d₀_perp ^ k - 1) / d₀_perp ^ k) := mul_comm _ _
    omega
  have hr_le_t : r ≤ t := by
    dsimp [r]
    have hsub : t + d₀_perp ^ k - 1 ≤ t * d₀_perp ^ k := by
      have : t + d₀_perp ^ k ≤ t * d₀_perp ^ k + 1 := by nlinarith
      omega
    calc (t + d₀_perp ^ k - 1) / d₀_perp ^ k ≤ (t * d₀_perp ^ k) / d₀_perp ^ k := Nat.div_le_div_right hsub
      _ = t := Nat.mul_div_cancel t (by omega)
  -- 1. Branchwidth ≤ w
  have hbw_M : HasBranchwidthLe (extCols (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k)) w :=
    series_iterCols_branchwidth_le hw hr1 hk1 g₀ t₀ φ₀ hφ₀ hg₀_noloop hg₀_nocoloop hrec_ex hbw₀
  -- 2. Minimum recovery ≥ t
  have hrec_M : ∀ R : Finset (Fin r × IterElem n₀ k),
      ∑ q ∈ R, seriesCols r (iterCols g₀ t₀ φ₀ k) q = (fun _ => iterTarget n₀ t₀ k) → t ≤ R.card := by
    intro R hR
    rw [seriesCols_recovery_iff] at hR
    have hcard_R : R.card = ∑ i : Fin r, (Finset.univ.filter (fun j : IterElem n₀ k => (i, j) ∈ R)).card := by
      have hpart : R = Finset.univ.biUnion (fun i : Fin r =>
          (Finset.univ.filter (fun j : IterElem n₀ k => (i, j) ∈ R)).image (fun j => (i, j))) := by
        ext ⟨i, j⟩; simp
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        exact hij (Prod.mk.inj hEq).1.symm
    have hlb_k := (iterCols_min_rec g₀ t₀ φ₀ hφ₀ hrec_lb hrec_ex k).1
    calc t ≤ r * d₀_perp ^ k := hd_ge
      _ = ∑ _i : Fin r, d₀_perp ^ k := by simp
      _ ≤ ∑ i : Fin r, (Finset.univ.filter (fun j : IterElem n₀ k => (i, j) ∈ R)).card :=
          Finset.sum_le_sum fun i _ => hlb_k _ (hR i)
      _ = R.card := hcard_R.symm
  -- Decay bound ρ^(d₀^k) ≤ η / t
  have hd0k_ge : L ≤ (d₀ : ℝ) ^ k := by
    have hk_ge : Real.log (max 1 L) / Real.log (d₀ : ℝ) ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have h1 : Real.log (max 1 L) ≤ Real.log (d₀ : ℝ) * (k : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hlogd0_pos).mp hk_ge
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_mul,
        Real.exp_log (by linarith), Real.rpow_natCast] at h2
    exact le_trans (le_max_right _ _) h2
  have hρ_pow_le : ρ ^ (d₀ ^ k) ≤ η / (t : ℝ) := by
    have hlog_le : Real.log ((t : ℝ) / η) ≤ Real.log (1 / ρ) * ((d₀ ^ k : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by exact_mod_cast hd0k_ge : L ≤ ((d₀ ^ k : ℕ) : ℝ)) hlogρ_pos.le
      rw [div_mul_cancel₀ _ hlogρ_pos.ne'] at this; rwa [mul_comm] at this
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos ht_pos hη0), Real.exp_mul, Real.exp_log (div_pos one_pos hρ_pos), Real.rpow_natCast] at hexp
    rw [one_div_pow] at hexp
    have hinv : (η / (t : ℝ))⁻¹ ≤ (ρ ^ (d₀ ^ k))⁻¹ := by simpa [inv_div] using hexp
    exact (inv_le_inv₀ (div_pos hη0 ht_pos) (pow_pos hρ_pos _)).mp hinv
  -- 3. BEC(p) error ≤ η
  have hbec_M : becBlockProb (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) p ≤ η := by
    have hraw := general_base_code_iter_decay (n₀ := n₀) hd₀
      (fun m => becBlockProb (iterCols g₀ t₀ φ₀ m) (iterTarget n₀ t₀ m) p)
      (fun m => Finset.sum_nonneg fun B _ =>
        mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)))
      (fun m => iterCols_becBlockProb_step g₀ t₀ φ₀ hφ₀ hblk_lb m hp0 hp_lt1.le) k
    have hdec := hraw.trans_eq (congrArg (fun z : ℝ => cbase⁻¹ * (cbase * z) ^ (d₀ ^ k : ℕ))
      (iterCols_becBlockProb_zero g₀ t₀ φ₀ p))
    have hser := series_becBlockProb_le r (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k) hp0 hp_lt1.le
    have hr_le' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_le_t
    have hpow_le : (cbase * p) ^ (d₀ ^ k) ≤ ρ ^ (d₀ ^ k) :=
      pow_le_pow_left₀ (mul_nonneg hcbase_pos.le hp0) (le_trans (le_max_left _ _) (le_max_right _ _)) _
    calc becBlockProb (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) p
        ≤ (r : ℝ) * becBlockProb (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k) p := hser
      _ ≤ (t : ℝ) * (cbase⁻¹ * (cbase * p) ^ (d₀ ^ k)) :=
          mul_le_mul hr_le' hdec (Finset.sum_nonneg fun B _ =>
            mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))) ht_pos.le
      _ ≤ (t : ℝ) * (1 * (η / (t : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (inv_le_one_of_one_le₀ hcbase_ge1) (le_trans hpow_le hρ_pow_le)
            (pow_nonneg (mul_nonneg hcbase_pos.le hp0) _) zero_le_one) ht_pos.le
      _ = η := by field_simp [ht_pos.ne']
  -- 4. BSC(α) exact MAP correlation ≥ 1 - η
  have hcorr_M : ∀ htr : (fun _ : Fin r => iterTarget n₀ t₀ k) ≠ 0,
      1 - η ≤ linViewCorr (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) α
        (linViewMapDec (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) α hα0 (by linarith) htr) := by
    intro htr
    have hraw := general_base_code_iter_decay (n₀ := n₀) hd₀
      (fun m => (linViewBMS (iterCols g₀ t₀ φ₀ m) (iterTarget n₀ t₀ m) α hα0 (by linarith) (iterTarget_ne_zero n₀ ht₀ m)).bhatt)
      (fun m => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (fun m => by
        have hstep := linViewBMS_fullSubst_bhatt_le (M := 2 ^ n₀) (d₀ := d₀) g₀ t₀ (iterCols g₀ t₀ φ₀ m) (iterTarget n₀ t₀ m)
          (iterPhi n₀ φ₀ m) (iterPhi_target n₀ hφ₀ m) α hα0 (by linarith) ht₀ (iterTarget_ne_zero n₀ ht₀ m) hblk_lb (Or.inl le_rfl)
        push_cast at hstep
        exact hstep) k
    have hdec := hraw.trans_eq (congrArg (fun z : ℝ => cbase⁻¹ * (cbase * z) ^ (d₀ ^ k : ℕ))
      (iterCols_bsc_bhatt_zero g₀ t₀ φ₀ ht₀ hα0 (by linarith)))
    have hge := series_linViewMapCorr_ge hr1 (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k) α hα0 (by linarith)
      (iterTarget_ne_zero n₀ ht₀ k)
    have hr_le' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_le_t
    have hpow_le : (cbase * Z₀) ^ (d₀ ^ k) ≤ ρ ^ (d₀ ^ k) :=
      pow_le_pow_left₀ (mul_nonneg hcbase_pos.le hZ0_nn) (le_trans (le_max_right _ _) (le_max_right _ _)) _
    have h2r_le : (r : ℝ) * (linViewBMS (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k) α hα0 (by linarith)
        (iterTarget_ne_zero n₀ ht₀ k)).bhatt ≤ η := by
      calc (r : ℝ) * (linViewBMS (iterCols g₀ t₀ φ₀ k) (iterTarget n₀ t₀ k) α hα0 (by linarith)
        (iterTarget_ne_zero n₀ ht₀ k)).bhatt
        ≤ (t : ℝ) * (cbase⁻¹ * (cbase * Z₀) ^ (d₀ ^ k)) :=
            mul_le_mul hr_le' hdec (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) ht_pos.le
        _ ≤ (t : ℝ) * (1 * (η / (t : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (inv_le_one_of_one_le₀ hcbase_ge1) (le_trans hpow_le hρ_pow_le)
              (pow_nonneg (mul_nonneg hcbase_pos.le hZ0_nn) _) zero_le_one) ht_pos.le
        _ = η := by field_simp [ht_pos.ne']
    exact (sub_le_sub_left h2r_le 1).trans hge
  -- 5. Matching Θ(t (ln t)^γ) bounds on m = r * n₀^k
  have hrat_pow : (((n₀ : ℝ) / (d₀_perp : ℝ)) ^ k) = ((d₀ : ℝ) ^ k) ^ γ := by
    rw [← Real.rpow_natCast ((n₀ : ℝ) / (d₀_perp : ℝ)) k, ← Real.rpow_natCast (d₀ : ℝ) k, ← Real.rpow_mul (by linarith)]
    have heq : ((n₀ : ℝ) / (d₀_perp : ℝ)) = (d₀ : ℝ) ^ γ := by
      dsimp [γ]; rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogd0_pos.ne',
        Real.exp_log (div_pos (by linarith) (by linarith))]
    conv_lhs => rw [heq]
    rw [← Real.rpow_mul (by linarith), mul_comm]
  have hm_lb : c * (t : ℝ) * (Real.log (t : ℝ)) ^ γ ≤ ((r * n₀ ^ k : ℕ) : ℝ) := by
    have hL_ge : (1 / Real.log (1 / ρ)) * Real.log (t : ℝ) ≤ L := by
      dsimp [L]; rw [div_eq_mul_inv (t : ℝ) η, Real.log_mul ht_pos.ne' (inv_ne_zero hη0.ne'), ← one_div, add_div]
      rw [one_div, inv_mul_eq_div]
      exact le_add_of_nonneg_right (div_nonneg hlogη_nn hlogρ_pos.le)
    have hrat_ge : c * (Real.log (t : ℝ)) ^ γ ≤ ((n₀ : ℝ) / (d₀_perp : ℝ)) ^ k := by
      rw [hrat_pow]; dsimp [c]; rw [← Real.mul_rpow (by positivity) hlogt_pos.le]
      exact Real.rpow_le_rpow (by positivity) (le_trans hL_ge hd0k_ge) hγ_nn
    have hd_ge' : (t : ℝ) ≤ (r : ℝ) * (d₀_perp : ℝ) ^ k := by exact_mod_cast hd_ge
    calc c * (t : ℝ) * (Real.log (t : ℝ)) ^ γ
        = (t : ℝ) * (c * (Real.log (t : ℝ)) ^ γ) := by ring
      _ ≤ ((r : ℝ) * (d₀_perp : ℝ) ^ k) * ((n₀ : ℝ) / (d₀_perp : ℝ)) ^ k :=
          mul_le_mul hd_ge' hrat_ge (by positivity) (by positivity)
      _ = ((r * n₀ ^ k : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_pow, div_pow]
          have hdp_ne : (d₀_perp : ℝ) ^ k ≠ 0 := by positivity
          field_simp [hdp_ne]
  have hd0k_le : (d₀ : ℝ) ^ k ≤ (d₀ : ℝ) * (1 + L) := by
    by_cases h1 : Nat.ceil (Real.log (max 1 L) / Real.log (d₀ : ℝ)) ≤ 1
    · rw [show k = 1 from max_eq_left h1, pow_one]; nlinarith
    · have hk_eq : k = Nat.ceil (Real.log (max 1 L) / Real.log (d₀ : ℝ)) := max_eq_right (by omega)
      have hk_lt : (k : ℝ) < Real.log (max 1 L) / Real.log (d₀ : ℝ) + 1 := by
        rw [hk_eq]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlogd0_pos.le)
      have h1' : Real.log (d₀ : ℝ) * (k : ℝ) ≤ Real.log (max 1 L) + Real.log (d₀ : ℝ) := by
        have := mul_le_mul_of_nonneg_right hk_lt.le hlogd0_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlogd0_pos.ne', one_mul] at this; rwa [mul_comm] at this
      have hexp := Real.exp_le_exp.mpr h1'
      rw [Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast, Real.exp_add,
          Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_log (by linarith)] at hexp
      have hmax : max 1 L ≤ 1 + L := max_le (by linarith) (by linarith)
      nlinarith
  have h1L_le : 1 + L ≤ K * Real.log (t : ℝ) := by
    have hL_eq : L = Real.log (t : ℝ) / Real.log (1 / ρ) + Real.log (1 / η) / Real.log (1 / ρ) := by
      dsimp [L]; rw [div_eq_mul_inv (t : ℝ) η, Real.log_mul ht_pos.ne' (inv_ne_zero hη0.ne'), ← one_div, add_div]
    rw [hL_eq]
    have hratio : 1 ≤ Real.log (t : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast ht))
    have h1 : 1 + Real.log (1 / η) / Real.log (1 / ρ) ≤
        (1 + Real.log (1 / η) / Real.log (1 / ρ)) * (Real.log (t : ℝ) / Real.log 2) := by
      nlinarith [div_nonneg hlogη_nn hlogρ_pos.le]
    dsimp [K]; ring_nf at h1 ⊢; linarith
  have hrat_le : ((n₀ : ℝ) / (d₀_perp : ℝ)) ^ k ≤ ((d₀ : ℝ) * K) ^ γ * (Real.log (t : ℝ)) ^ γ := by
    rw [hrat_pow, ← Real.mul_rpow (by positivity) hlogt_pos.le]
    exact Real.rpow_le_rpow (by positivity) (le_trans hd0k_le (by nlinarith)) hγ_nn
  have hm_ub : ((r * n₀ ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by
    have hr_le_real : (r : ℝ) ≤ (t : ℝ) / (d₀_perp : ℝ) ^ k + 1 := by
      have hdiv' : (r : ℝ) * (d₀_perp : ℝ) ^ k ≤ (t : ℝ) + (d₀_perp : ℝ) ^ k := by
        exact_mod_cast le_trans (Nat.div_mul_le_self (t + d₀_perp ^ k - 1) (d₀_perp ^ k)) (Nat.sub_le _ _)
      have hdk_rpos : (0 : ℝ) < (d₀_perp : ℝ) ^ k := by positivity
      have := (le_div_iff₀ hdk_rpos).mpr hdiv'
      rwa [add_div, div_self hdk_rpos.ne'] at this
    have hlogt_le_t : Real.log (t : ℝ) ≤ (t : ℝ) := le_trans (Real.log_le_sub_one_of_pos ht_pos) (by linarith)
    have hd0k_le_t : (d₀ : ℝ) ^ k ≤ (d₀ : ℝ) * K * (t : ℝ) := by
      calc (d₀ : ℝ) ^ k ≤ (d₀ : ℝ) * (1 + L) := hd0k_le
        _ ≤ (d₀ : ℝ) * (K * Real.log (t : ℝ)) := by nlinarith
        _ ≤ (d₀ : ℝ) * (K * (t : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogt_le_t hK_pos.le) (Nat.cast_nonneg _)
        _ = (d₀ : ℝ) * K * (t : ℝ) := by ring
    have hd0pk_le_t : (d₀_perp : ℝ) ^ k ≤ (d₀ : ℝ) * K * (t : ℝ) :=
      le_trans (pow_le_pow_left₀ (by linarith) (by exact_mod_cast hd_ord) k) hd0k_le_t
    have hdp_ne : (d₀_perp : ℝ) ^ k ≠ 0 := by positivity
    calc ((r * n₀ ^ k : ℕ) : ℝ)
        = (r : ℝ) * (n₀ : ℝ) ^ k := by push_cast; rfl
      _ ≤ ((t : ℝ) / (d₀_perp : ℝ) ^ k + 1) * (n₀ : ℝ) ^ k := mul_le_mul_of_nonneg_right hr_le_real (by positivity)
      _ = ((t : ℝ) + (d₀_perp : ℝ) ^ k) * ((n₀ : ℝ) / (d₀_perp : ℝ)) ^ k := by rw [div_pow]; field_simp [hdp_ne]
      _ ≤ ((t : ℝ) + (d₀ : ℝ) * K * (t : ℝ)) * ((n₀ : ℝ) / (d₀_perp : ℝ)) ^ k := by gcongr
      _ = (1 + (d₀ : ℝ) * K) * (t : ℝ) * ((n₀ : ℝ) / (d₀_perp : ℝ)) ^ k := by ring
      _ ≤ (1 + (d₀ : ℝ) * K) * (t : ℝ) * (((d₀ : ℝ) * K) ^ γ * (Real.log (t : ℝ)) ^ γ) :=
          mul_le_mul_of_nonneg_left hrat_le (by positivity)
      _ = C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by dsimp [C]; ring
  have htr : (fun _ : Fin r => iterTarget n₀ t₀ k) ≠ 0 :=
    fun h => iterTarget_ne_zero n₀ ht₀ k (congrFun h ⟨0, by omega⟩)
  exact ⟨r, k, hr1, hk1, hbw_M, hrec_M, hbec_M, ⟨htr, hcorr_M htr⟩, hm_lb, hm_ub⟩

/-! ### 3. End-to-End Instantiation for Extended Binary Golay Code `G₂₄` -/

private def g24Phi : (Fin 12 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma g24_noloop (a : Fin 23) : g24UnmarkedCols a ≠ 0 := by
  fin_cases a <;> decide

private lemma g24_nocoloop (a : Fin 23) :
    g24UnmarkedCols a ∈ Submodule.span (ZMod 2)
      (extCols g24UnmarkedCols g24Target '' ((Finset.univ.erase (some a) : Finset (Option (Fin 23))) : Set (Option (Fin 23)))) := by
  -- Every column of G₂₄ is in the span of the remaining 23 columns because G₂₄^⊥ = G₂₄ has min distance 8 > 1!
  -- Equivalently, there is no dual functional x with x · g24Cols(a+1) = 1 and x · g24Cols(c) = 0 for all c ≠ a+1.
  by_contra hnot
  set U := Submodule.span (ZMod 2)
    (extCols g24UnmarkedCols g24Target '' ((Finset.univ.erase (some a) : Finset (Option (Fin 23))) : Set (Option (Fin 23))))
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  -- Extend a functional vanishing on U and nonzero on g24UnmarkedCols a
  have hne : g24UnmarkedCols a ∉ U := hnot
  have hmk_ne : U.mkQ (g24UnmarkedCols a) ≠ 0 := fun h => hne ((Submodule.Quotient.mk_eq_zero U).mp h)
  obtain ⟨ψ, hψ⟩ := exists_dual_eq_one hmk_ne
  let f : (Fin 12 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ.comp U.mkQ
  let x : Fin 12 → ZMod 2 := fun i => f (Pi.single i 1)
  have hf_eq : ∀ v : Fin 12 → ZMod 2, f v = ∑ i : Fin 12, x i * v i := fun v => by
    have hv : v = ∑ i : Fin 12, v i • Pi.single i (1 : ZMod 2) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Pi.single_eq_same]
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hx_a : g24Encode x a.succ = 1 := by
    unfold g24Encode; rw [← hf_eq (g24Cols a.succ)]; exact hψ
  have hx_other : ∀ c : Fin 24, c ≠ a.succ → g24Encode x c = 0 := by
    intro c hc
    unfold g24Encode; rw [← hf_eq (g24Cols c)]
    have hmem : g24Cols c ∈ U := by
      by_cases hc0 : c = 0
      · subst hc0; exact Submodule.subset_span ⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, rfl⟩
      · set b : Fin 23 := ⟨c.1 - 1, by omega⟩
        have hb_succ : b.succ = c := Fin.ext (by dsimp [b]; omega)
        have hba : b ≠ a := fun h => hc (by rw [← hb_succ, h])
        exact Submodule.subset_span ⟨some b, Finset.mem_erase.mpr ⟨by simp [hba], Finset.mem_univ _⟩, by simp [extCols, g24UnmarkedCols, hb_succ]⟩
    change ψ (U.mkQ (g24Cols c)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hmem, map_zero]
  have hx_ne : x ≠ 0 := fun h0 => by rw [h0] at hx_a; simp [g24Encode] at hx_a
  have hwt8 := g24_min_dist_eight x hx_ne
  have hwt1 : binWt (g24Encode x) ≤ 1 := by
    unfold binWt
    calc (Finset.univ.filter (fun c : Fin 24 => g24Encode x c ≠ 0)).card
        ≤ ({a.succ} : Finset (Fin 24)).card := Finset.card_le_card fun c hc => by
          by_contra hne; exact (Finset.mem_filter.mp hc).2 (hx_other c (Finset.mem_singleton.not.mp hne))
      _ = 1 := Finset.card_singleton _
  omega

/-- **Theorem 5, Part 4 (End-to-End Extended Binary Golay Code `G₂₄`):**
For `p₀ = 2^{-23/6}`, every `p ∈ [0, p₀)`, every `α ∈ [0, 1/2)` with `2√(α(1-α)) < p₀`, and every
`η ∈ (0, 1)`, series compositions of iterated `2`-sums of punctured `G₂₄` achieve `bw ≤ 9`,
minimum recovery `d ≥ t`, `BEC(p)` error `≤ η`, `BSC(α)` exact MAP correlation `≥ 1 - η`, and
length `m = Θ(t (ln t)^{ln(23/7)/ln 7})`. -/
theorem g24_end_to_end {p α η : ℝ}
    (hp0 : 0 ≤ p) (hp_thr : p < (2 : ℝ) ^ (-((23 : ℝ) / 6)))
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hZ_thr : 2 * Real.sqrt (α * (1 - α)) < (2 : ℝ) ^ (-((23 : ℝ) / 6)))
    (hη0 : 0 < η) (hη1 : η < 1) :
    let γ := Real.log ((23 : ℝ) / 7) / Real.log 7
    ∃ c > 0, ∃ C > 0, ∀ t : ℕ, 2 ≤ t →
      ∃ r k : ℕ, 1 ≤ r ∧ 1 ≤ k ∧
        HasBranchwidthLe (extCols (seriesCols r (iterCols g24UnmarkedCols g24Target g24Phi k))
          (fun _ => iterTarget 23 g24Target k)) 9 ∧
        (∀ R : Finset (Fin r × IterElem 23 k),
          ∑ q ∈ R, seriesCols r (iterCols g24UnmarkedCols g24Target g24Phi k) q =
            (fun _ => iterTarget 23 g24Target k) → t ≤ R.card) ∧
        becBlockProb (seriesCols r (iterCols g24UnmarkedCols g24Target g24Phi k))
          (fun _ => iterTarget 23 g24Target k) p ≤ η ∧
        (∃ htr : (fun _ : Fin r => iterTarget 23 g24Target k) ≠ 0,
          1 - η ≤ linViewCorr (seriesCols r (iterCols g24UnmarkedCols g24Target g24Phi k))
            (fun _ => iterTarget 23 g24Target k) α
            (linViewMapDec (seriesCols r (iterCols g24UnmarkedCols g24Target g24Phi k))
              (fun _ => iterTarget 23 g24Target k) α hα0 (by linarith) htr)) ∧
        c * (t : ℝ) * (Real.log (t : ℝ)) ^ γ ≤ ((r * 23 ^ k : ℕ) : ℝ) ∧
        ((r * 23 ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by
  obtain ⟨hrec_lb, ⟨R₀, _, hR₀⟩, hblk_lb, _⟩ := g24_punctured_invariants
  have hbw_ext : HasBranchwidthLe (extCols g24UnmarkedCols g24Target) 9 := by
    let e : Option (Fin 23) ≃ Fin 24 :=
      { toFun := fun x => match x with | none => 0 | some j => j.succ
        invFun := fun c => if h : c.1 = 0 then none else some ⟨c.1 - 1, by omega⟩
        left_inv := fun x => by cases x with | none => simp | some j => simp
        right_inv := fun c => by by_cases h : c.1 = 0 <;> simp [h] <;> apply Fin.ext <;> simp <;> omega }
    have hcols : ∀ x : Option (Fin 23), extCols g24UnmarkedCols g24Target x = g24Cols (e x) := fun x => by
      cases x <;> rfl
    refine branchwidth_congr_rank (extCols g24UnmarkedCols g24Target) g24Cols e ?_ g24_branchwidth_le_nine
    exact matroidRank_congr_columns (e := e) hcols
  have hφ : g24Phi g24Target = 1 := by decide
  have hthr_eq : -(((23 : ℕ) : ℝ) / (((7 : ℕ) : ℝ) - 1)) = -((23 : ℝ) / 6) := by norm_num
  rw [← hthr_eq] at hp_thr hZ_thr
  exact general_base_code_end_to_end (n₀ := 23) (d₀ := 7) (d₀_perp := 7) (w := 9)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    g24UnmarkedCols g24Target g24Phi hφ g24_noloop g24_nocoloop
    hrec_lb ⟨R₀, hR₀⟩ hblk_lb hbw_ext hp0 hp_thr hα0 hα1 hZ_thr hη0 hη1

/-! ### 4. End-to-End Instantiation for Primal–Dual GV Base Codes (Arbitrary `γ > 0`) -/

/-- Double-orthogonality over `ZMod 2`: `v ⊥ ker(H)` implies `v ∈ rowspan(H)`. -/
private lemma mem_rowspan_of_ortho_ker {N r₀ : ℕ} (H : Fin r₀ → Fin N → ZMod 2)
    (v : Fin N → ZMod 2)
    (hortho : ∀ c : Fin N → ZMod 2, (∀ i : Fin r₀, ∑ j : Fin N, H i j * c j = 0) →
      ∑ j : Fin N, v j * c j = 0) :
    ∃ u : Fin r₀ → ZMod 2, v = fun j => ∑ i : Fin r₀, u i * H i j := by
  let dot (w : Fin N → ZMod 2) : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ j : Fin N, w j * x j
      map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s x => by simp [mul_left_comm, ← Finset.mul_sum] }
  have hker : (⨅ i, LinearMap.ker (dot (H i))) ≤ LinearMap.ker (dot v) := by
    intro c hc
    exact hortho c (fun i => (Submodule.mem_iInf _).mp hc i)
  have hmem := mem_span_of_iInf_ker_le_ker (L := fun i => dot (H i)) (K := dot v) hker
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem
  refine ⟨u, funext fun j => ?_⟩
  have hdot (w : Fin N → ZMod 2) : dot w (Pi.single j 1) = w j := by
    change ∑ i : Fin N, w i * (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) i = w j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have h := LinearMap.congr_fun hu.symm (Pi.single j 1)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hdot] using h

set_option maxHeartbeats 1000000 in
/-- **Theorem 5, Part 4 (End-to-End Arbitrary Constant-Branchwidth Exponents `γ > 0`):**
For every `γ > 0`, there exist a constant branchwidth `w`, thresholds `p₀ > 0` and `α₀ ∈ (0, 1/2)`,
and a fixed binary linear base port `(g₀ : Fin n₀ → V₀, t₀, φ₀)` such that for every `p ∈ [0, p₀)`,
every `α ∈ [0, α₀)`, and every `η ∈ (0, 1)`, there exists `C > 0` such that for every `t ≥ 2`,
there exist `r, k ≥ 1` with `M := seriesCols r (iterCols g₀ t₀ φ₀ k)` satisfying:
1. `bw(M) ≤ w`,
2. minimum recovery `d ≥ t`,
3. `BEC(p)` error `≤ η`,
4. `BSC(α)` exact MAP correlation `≥ 1 - η`,
5. length `m = r * n₀^k ≤ C * t * (ln t)^γ`. -/
theorem gv_arbitrary_exponent_end_to_end {γ : ℝ} (hγ : 0 < γ) :
    ∃ (w n₀ : ℕ) (_ : NeZero n₀) (p₀ α₀ : ℝ)
      (V₀ : Type) (_ : Fintype V₀) (_ : AddCommGroup V₀) (_ : Module (ZMod 2) V₀)
      (_ : Module.Finite (ZMod 2) V₀)
      (g₀ : Fin n₀ → V₀) (t₀ : V₀) (φ₀ : V₀ →ₗ[ZMod 2] ZMod 2),
      φ₀ t₀ = 1 ∧ 0 < p₀ ∧ 0 < α₀ ∧ α₀ < 1 / 2 ∧
      ∀ {p α η : ℝ}, 0 ≤ p → p < p₀ → ∀ (ha : 0 ≤ α), α < α₀ → 0 < η → η < 1 →
        ∃ C > 0, ∀ t : ℕ, 2 ≤ t →
          ∃ r k : ℕ, 1 ≤ r ∧ 1 ≤ k ∧
            HasBranchwidthLe (extCols (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k)) w ∧
            (∀ R : Finset (Fin r × IterElem n₀ k),
              ∑ q ∈ R, seriesCols r (iterCols g₀ t₀ φ₀ k) q = (fun _ => iterTarget n₀ t₀ k) → t ≤ R.card) ∧
            becBlockProb (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) p ≤ η ∧
            (∃ (ha1 : α ≤ 1) (htr : (fun _ : Fin r => iterTarget n₀ t₀ k) ≠ 0),
              1 - η ≤ linViewCorr (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) α
                (linViewMapDec (seriesCols r (iterCols g₀ t₀ φ₀ k)) (fun _ => iterTarget n₀ t₀ k) α ha ha1 htr)) ∧
            ((r * n₀ ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by
  obtain ⟨N, H, hN20, hker_wt, hrow_wt, hN_exp⟩ := exists_primal_dual_gv_base_code (half_pos hγ)
  let C₀ : Submodule (ZMod 2) (Fin N → ZMod 2) :=
    { carrier := {c | ∀ i : Fin (N / 2), ∑ j : Fin N, H i j * c j = 0}
      zero_mem' := fun _ => by simp
      add_mem' := fun {a b} ha hb i => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]
      smul_mem' := fun s {a} ha i => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, ha i, mul_zero] }
  let V₀ : Type := C₀ →ₗ[ZMod 2] ZMod 2
  letI : Finite V₀ := Finite.of_injective
    (DFunLike.coe : (C₀ →ₗ[ZMod 2] ZMod 2) → (C₀ → ZMod 2)) DFunLike.coe_injective
  letI : Fintype V₀ := Fintype.ofFinite _
  let col : Fin N → V₀ := fun j =>
    { toFun := fun c => c.1 j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let n₀ : ℕ := N - 1
  haveI : NeZero n₀ := ⟨by dsimp [n₀]; omega⟩
  let t₀ : V₀ := col ⟨0, by omega⟩
  let g₀ : Fin n₀ → V₀ := fun j => col ⟨j.1 + 1, by omega⟩
  have hcol_ne : ∀ j : Fin N, col j ≠ 0 := by
    intro j h0
    have hortho : ∀ c : Fin N → ZMod 2, (∀ i : Fin (N / 2), ∑ k : Fin N, H i k * c k = 0) →
        ∑ k : Fin N, ((Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) k) * c k = 0 := by
      intro c hc
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, one_mul]
        exact LinearMap.congr_fun h0 ⟨c, hc⟩
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    obtain ⟨u, hu⟩ := mem_rowspan_of_ortho_ker H (Pi.single j 1) hortho
    have hu_ne : (fun k => ∑ i : Fin (N / 2), u i * H i k) ≠ 0 := by
      rw [← hu]; intro h; exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [Pi.single_eq_same] using congrFun h j)
    have hwt := hrow_wt u hu_ne
    rw [← hu] at hwt
    have hwt1 : binWt (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) = 1 := by
      unfold binWt
      have : Finset.univ.filter (fun k : Fin N => (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) k ≠ 0) = {j} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hkj : k = j <;> simp [hkj, Pi.single_apply]
      rw [this, Finset.card_singleton]
    omega
  obtain ⟨φ₀, hφ₀⟩ := exists_dual_eq_one (hcol_ne ⟨0, by omega⟩)
  -- Every column is a non-coloop (no weight-1 codeword in C₀ = ker H)
  have hcol_nocoloop : ∀ j : Fin N, col j ∈ Submodule.span (ZMod 2)
      (col '' ((Finset.univ.erase j : Finset (Fin N)) : Set (Fin N))) := by
    intro j; by_contra hnot
    set U := Submodule.span (ZMod 2) (col '' ((Finset.univ.erase j : Finset (Fin N)) : Set (Fin N)))
    have hmk : U.mkQ (col j) ≠ 0 := fun h => hnot ((Submodule.Quotient.mk_eq_zero U).mp h)
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one hmk
    -- Double dual: ψ ∘ U.mkQ : V₀ →ₗ ZMod 2 corresponds to some c ∈ C₀!
    obtain ⟨⟨c, hc⟩, hceq⟩ := (Module.evalEquiv (ZMod 2) C₀).surjective (ψ.comp U.mkQ)
    have hcj : c j = 1 := by
      have := LinearMap.congr_fun hceq (col j)
      exact this.trans hψ
    have hck : ∀ k : Fin N, k ≠ j → c k = 0 := by
      intro k hkj
      have := LinearMap.congr_fun hceq (col k)
      have hmem : col k ∈ U := Submodule.subset_span ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, rfl⟩
      have h0 : (ψ.comp U.mkQ) (col k) = 0 := by
        change ψ (U.mkQ (col k)) = 0; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hmem, map_zero]
      exact this.trans h0
    have hc_ne : c ≠ 0 := fun h0 => by subst h0; simp at hcj
    have hwt := hker_wt c hc_ne hc
    have hwt1 : binWt c ≤ 1 := by
      unfold binWt
      calc (Finset.univ.filter (fun k : Fin N => c k ≠ 0)).card
          ≤ ({j} : Finset (Fin N)).card := Finset.card_le_card fun k hk => by
            by_contra hne; exact (Finset.mem_filter.mp hk).2 (hck k (Finset.mem_singleton.not.mp hne))
        _ = 1 := Finset.card_singleton _
    omega
  have hg₀_noloop : ∀ a : Fin n₀, g₀ a ≠ 0 := fun a => hcol_ne ⟨a.1 + 1, by omega⟩
  have hg₀_nocoloop : ∀ a : Fin n₀, g₀ a ∈ Submodule.span (ZMod 2)
      (extCols g₀ t₀ '' ((Finset.univ.erase (some a) : Finset (Option (Fin n₀))) : Set (Option (Fin n₀)))) := by
    intro a
    have h := hcol_nocoloop ⟨a.1 + 1, by omega⟩
    have himg : col '' ((Finset.univ.erase (⟨a.1 + 1, by omega⟩ : Fin N) : Finset (Fin N)) : Set (Fin N)) =
        extCols g₀ t₀ '' ((Finset.univ.erase (some a) : Finset (Option (Fin n₀))) : Set (Option (Fin n₀))) := by
      ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨k, hk, rfl⟩
        by_cases hk0 : k.1 = 0
        · exact ⟨none, by simp, by simp [extCols, t₀, show k = ⟨0, by omega⟩ from Fin.ext hk0]⟩
        · refine ⟨some ⟨k.1 - 1, by omega⟩, ?_, ?_⟩
          · intro hEq; apply hk; apply Fin.ext; change k.1 = a.1 + 1; have := congrArg Fin.val (Option.some.inj hEq); dsimp at this; omega
          · simp [extCols, g₀]; congr 1; apply Fin.ext; dsimp; omega
      · rintro ⟨x, hx, rfl⟩
        cases x with
        | none => exact ⟨⟨0, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp), rfl⟩
        | some b =>
          refine ⟨⟨b.1 + 1, by omega⟩, ?_, rfl⟩
          intro h; apply hx; congr 1; ext; have := congrArg Fin.val h; dsimp at this; omega
    rwa [← himg]
  -- Recovery lower bound & existence: every recovery has |R| ≥ N / 10
  have hrec_lb : ∀ R : Finset (Fin n₀), ∑ a ∈ R, g₀ a = t₀ → N / 10 ≤ R.card := by
    intro R hR
    let v : Fin N → ZMod 2 := fun k =>
      if h : k.1 = 0 then 1 else if (⟨k.1 - 1, by omega⟩ : Fin n₀) ∈ R then 1 else 0
    have hortho : ∀ c : Fin N → ZMod 2, (∀ i : Fin (N / 2), ∑ k : Fin N, H i k * c k = 0) →
        ∑ k : Fin N, v k * c k = 0 := by
      intro c hc
      have hRc := LinearMap.congr_fun hR ⟨c, hc⟩
      have hsum : (∑ a ∈ R, g₀ a) ⟨c, hc⟩ = ∑ a ∈ R, c ⟨a.1 + 1, by omega⟩ := by
        rw [LinearMap.sum_apply]; rfl
      rw [hsum] at hRc
      have hv_sum : ∑ k : Fin N, v k * c k = c ⟨0, by omega⟩ + ∑ a ∈ R, c ⟨a.1 + 1, by omega⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
        have h0 : v ⟨0, by omega⟩ * c ⟨0, by omega⟩ = c ⟨0, by omega⟩ := by simp [v]
        rw [h0]; congr 1
        have hrest : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), v k * c k =
            ∑ a : Fin n₀, (if a ∈ R then (1 : ZMod 2) else 0) * c ⟨a.1 + 1, by omega⟩ := by
          refine Finset.sum_bij (fun k hk => (⟨k.1 - 1, by omega⟩ : Fin n₀)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ h
            have h1 : k₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hk₁).1 (Fin.ext h0)
            have h2 : k₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hk₂).1 (Fin.ext h0)
            have hv := congrArg Fin.val h; dsimp at hv; ext; omega
          · intro a _
            refine ⟨⟨a.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp), Finset.mem_univ _⟩, by ext; simp⟩
          · intro k hk
            have hk0 : k.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hk).1 (Fin.ext h0)
            have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin N) = k := Fin.ext (by change k.1 - 1 + 1 = k.1; omega)
            simp [v, hk0, hkeq]
        rw [hrest]
        have hf : Finset.univ.filter (fun a : Fin n₀ => a ∈ R) = R := by ext a; simp
        rw [← hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ R <;> simp [ha]
      rw [hv_sum, hRc]; exact zmod2_add_self_mod _
    obtain ⟨u, hu⟩ := mem_rowspan_of_ortho_ker H v hortho
    have hu_ne : (fun k => ∑ i : Fin (N / 2), u i * H i k) ≠ 0 := by
      rw [← hu]; intro h; exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v] using congrFun h ⟨0, by omega⟩)
    have hwt := hrow_wt u hu_ne
    rw [← hu] at hwt
    have hwt_v : binWt v ≤ 1 + R.card := by
      unfold binWt
      have hsub : Finset.univ.filter (fun k : Fin N => v k ≠ 0) ⊆
          insert (⟨0, by omega⟩ : Fin N) (R.image (fun a : Fin n₀ => (⟨a.1 + 1, by omega⟩ : Fin N))) := by
        intro k hk
        by_cases hk0 : k.1 = 0
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hk0))
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, ?_, Fin.ext (by change k.1 - 1 + 1 = k.1; omega)⟩))
          have hvk := (Finset.mem_filter.mp hk).2
          simp only [v, hk0, ↓reduceDIte] at hvk
          by_contra hnot; simp [hnot] at hvk
      calc (Finset.univ.filter (fun k : Fin N => v k ≠ 0)).card
          ≤ (insert (⟨0, by omega⟩ : Fin N) (R.image (fun a : Fin n₀ => (⟨a.1 + 1, by omega⟩ : Fin N)))).card :=
            Finset.card_le_card hsub
        _ ≤ 1 + (R.image (fun a : Fin n₀ => (⟨a.1 + 1, by omega⟩ : Fin N))).card := by
            simpa [add_comm] using Finset.card_insert_le _ _
        _ ≤ 1 + R.card := Nat.add_le_add_left Finset.card_image_le 1
    omega
  -- Existence of a recovery of t₀ from g₀ (from hcol_nocoloop 0)
  have hrec_ex : ∃ R : Finset (Fin n₀), ∑ a ∈ R, g₀ a = t₀ := by
    have hmem := hcol_nocoloop ⟨0, by omega⟩
    have hrep : ∀ w ∈ Submodule.span (ZMod 2) (col '' ((Finset.univ.erase (⟨0, by omega⟩ : Fin N) : Finset (Fin N)) : Set (Fin N))),
        ∃ R : Finset (Fin n₀), ∑ a ∈ R, g₀ a = w := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, hk, rfl⟩
        have hk0 : k.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        refine ⟨{⟨k.1 - 1, by omega⟩}, ?_⟩
        simp [g₀]; congr 1; apply Fin.ext; dsimp; omega
      · exact ⟨∅, by simp⟩
      · rintro u₁ u₂ _ _ ⟨R₁, rfl⟩ ⟨R₂, rfl⟩
        refine ⟨symmDiff R₁ R₂, ?_⟩
        rw [binary_sum_symmDiff]
      · rintro s u _ ⟨R, rfl⟩
        rcases zmod2_zero_or_one s with rfl | rfl
        · exact ⟨∅, by simp⟩
        · exact ⟨R, by simp⟩
    exact hrep t₀ hmem
  -- Blocker lower bound: every blocker B has |B| ≥ N / 10
  have hblk_lb : ∀ B : Finset (Fin n₀), (linPortClutter g₀ t₀).isBlk B → N / 10 ≤ B.card := by
    intro B hB
    -- t₀ ∉ span(g₀ '' (univ \ B)), so ∃ c ∈ C₀ with c 0 = 1 and c (a+1) = 0 for all a ∉ B!
    set U := Submodule.span (ZMod 2) (g₀ '' ((Finset.univ \ B : Finset (Fin n₀)) : Set (Fin n₀)))
    have hnot : t₀ ∉ U := by
      intro hmem
      have hrep : ∀ w ∈ U, ∃ R ⊆ Finset.univ \ B, ∑ a ∈ R, g₀ a = w := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨a, ha, rfl⟩; exact ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp⟩
        · exact ⟨∅, Finset.empty_subset _, by simp⟩
        · rintro u₁ u₂ _ _ ⟨R₁, hR₁, rfl⟩ ⟨R₂, hR₂, rfl⟩
          refine ⟨symmDiff R₁ R₂, fun a ha => by
            rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hR₁ h1
            · exact hR₂ h2, ?_⟩
          rw [binary_sum_symmDiff]
        · rintro s u _ ⟨R, hR, rfl⟩
          rcases zmod2_zero_or_one s with rfl | rfl
          · exact ⟨∅, Finset.empty_subset _, by simp⟩
          · exact ⟨R, hR, by simp⟩
      exact hB (hrep t₀ hmem)
    have hmk : U.mkQ t₀ ≠ 0 := fun h => hnot ((Submodule.Quotient.mk_eq_zero U).mp h)
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one hmk
    obtain ⟨⟨c, hc⟩, hceq⟩ := (Module.evalEquiv (ZMod 2) C₀).surjective (ψ.comp U.mkQ)
    have hc0 : c ⟨0, by omega⟩ = 1 := by
      have := LinearMap.congr_fun hceq t₀
      exact this.trans hψ
    have hc_ne : c ≠ 0 := fun h0 => by subst h0; simp at hc0
    have hwt := hker_wt c hc_ne hc
    have hwt_le : binWt c ≤ 1 + B.card := by
      unfold binWt
      have hsub : Finset.univ.filter (fun k : Fin N => c k ≠ 0) ⊆
          insert (⟨0, by omega⟩ : Fin N) (B.image (fun a : Fin n₀ => (⟨a.1 + 1, by omega⟩ : Fin N))) := by
        intro k hk
        by_cases hk0 : k.1 = 0
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hk0))
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, ?_, Fin.ext (by change k.1 - 1 + 1 = k.1; omega)⟩))
          by_contra hnotB
          have hmemU : g₀ ⟨k.1 - 1, by omega⟩ ∈ U :=
            Submodule.subset_span ⟨⟨k.1 - 1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotB⟩, rfl⟩
          have h0 := LinearMap.congr_fun hceq (g₀ ⟨k.1 - 1, by omega⟩)
          have hq0 : (ψ.comp U.mkQ) (g₀ ⟨k.1 - 1, by omega⟩) = 0 := by
            change ψ (U.mkQ _) = 0; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hmemU, map_zero]
          have hck0 : c k = 0 := by
            have h1 := h0.trans hq0
            have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin N) = k := Fin.ext (by change k.1 - 1 + 1 = k.1; omega)
            change c ⟨k.1 - 1 + 1, by omega⟩ = 0 at h1
            rwa [hk_eq] at h1
          exact (Finset.mem_filter.mp hk).2 hck0
      calc (Finset.univ.filter (fun k : Fin N => c k ≠ 0)).card
          ≤ (insert (⟨0, by omega⟩ : Fin N) (B.image (fun a : Fin n₀ => (⟨a.1 + 1, by omega⟩ : Fin N)))).card :=
            Finset.card_le_card hsub
        _ ≤ 1 + (B.image (fun a : Fin n₀ => (⟨a.1 + 1, by omega⟩ : Fin N))).card := by
            simpa [add_comm] using Finset.card_insert_le _ _
        _ ≤ 1 + B.card := Nat.add_le_add_left Finset.card_image_le 1
    omega
  -- Branchwidth ≤ (N + 2) / 3 + 1 via hasBranchwidthLe_tripartition
  let w : ℕ := (N + 2) / 3 + 1
  have hbw₀ : HasBranchwidthLe (extCols g₀ t₀) w := by
    have htri := hasBranchwidthLe_tripartition (by omega : 1 ≤ N) col
    have hbw_col : HasBranchwidthLe col w := by
      rcases htri with ⟨T, hdec, hle⟩
      refine ⟨T, hdec, fun A hA => le_trans (hle A hA) ?_⟩
      dsimp [w]; omega
    let e : Option (Fin n₀) ≃ Fin N :=
      { toFun := fun x => match x with | none => ⟨0, by omega⟩ | some j => ⟨j.1 + 1, by omega⟩
        invFun := fun k => if h : k.1 = 0 then none else some ⟨k.1 - 1, by omega⟩
        left_inv := fun x => by cases x with | none => simp | some j => simp
        right_inv := fun k => by by_cases h : k.1 = 0 <;> simp [h] <;> apply Fin.ext <;> simp <;> omega }
    have hcols : ∀ x : Option (Fin n₀), extCols g₀ t₀ x = col (e x) := fun x => by cases x <;> rfl
    refine branchwidth_congr_rank (extCols g₀ t₀) col e ?_ hbw_col
    exact matroidRank_congr_columns (e := e) hcols
  -- Exponent comparison: γ₀ = ln(n₀ / (N/10)) / ln(N/10) < γ
  let d₀ : ℕ := N / 10
  let p₀ : ℝ := (2 : ℝ) ^ (-((n₀ : ℝ) / ((d₀ : ℝ) - 1)))
  have hp₀_pos : 0 < p₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hp₀_le1 : p₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (show 2 ≤ d₀ by dsimp [d₀]; omega)
    exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (by linarith)))
  -- Pick α₀ = min (1/4) (p₀^2 / 8) so α₀ ∈ (0, 1/2) and α < α₀ ⇒ 2√(α(1-α)) < p₀
  let α₀ : ℝ := min (1 / 4 : ℝ) (p₀ ^ 2 / 8)
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (by positivity)
  have hα₀_lt : α₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨w, n₀, inferInstance, p₀, α₀, V₀, inferInstance, inferInstance, inferInstance, inferInstance,
    g₀, t₀, φ₀, hφ₀, hp₀_pos, hα₀_pos, hα₀_lt, ?_⟩
  intro p α η hp0 hp_lt hα0 hα_lt hη0 hη1
  have hα1 : α < 1 / 2 := lt_trans hα_lt hα₀_lt
  have hZ_thr : 2 * Real.sqrt (α * (1 - α)) < p₀ := by
    have hα_le : α < p₀ ^ 2 / 8 := lt_of_lt_of_le hα_lt (min_le_right _ _)
    have hprod : 4 * (α * (1 - α)) < p₀ ^ 2 := by nlinarith
    have hsq : Real.sqrt (4 * (α * (1 - α))) < p₀ := by
      rw [← Real.sqrt_sq hp₀_pos.le]; exact Real.sqrt_lt_sqrt (by nlinarith) hprod
    have h2 : 2 * Real.sqrt (α * (1 - α)) = Real.sqrt (4 * (α * (1 - α))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  obtain ⟨c, _, C, hC_pos, hgen⟩ := general_base_code_end_to_end (n₀ := n₀) (d₀ := d₀) (d₀_perp := d₀) (w := w)
    (by dsimp [d₀]; omega) (by dsimp [d₀]; omega) le_rfl (by dsimp [d₀, n₀]; omega) (by dsimp [w]; omega)
    g₀ t₀ φ₀ hφ₀ hg₀_noloop hg₀_nocoloop hrec_lb hrec_ex hblk_lb hbw₀ hp0 hp_lt hα0 hα1 hZ_thr hη0 hη1
  set γ₀ := Real.log ((n₀ : ℝ) / (d₀ : ℝ)) / Real.log (d₀ : ℝ)
  have hγ₀_lt : γ₀ < γ := by
    have hN30' : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
    have hd0_gt : (N : ℝ) / 10 - 1 < (d₀ : ℝ) := by
      have : N < (d₀ + 1) * 10 := by dsimp [d₀]; omega
      have h' : (N : ℝ) < ((d₀ : ℝ) + 1) * 10 := by exact_mod_cast this
      linarith
    have hd0_ge_half : (N : ℝ) / 20 ≤ (d₀ : ℝ) := by linarith
    have hn0_eq : (n₀ : ℝ) = (N : ℝ) - 1 := by dsimp [n₀]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlog_den_pos : 0 < Real.log ((N : ℝ) / 10 - 1) := Real.log_pos (by linarith)
    have hlog_d0_ge : Real.log ((N : ℝ) / 10 - 1) ≤ Real.log (d₀ : ℝ) :=
      Real.log_le_log (by linarith) hd0_gt.le
    have hnum_le : Real.log ((n₀ : ℝ) / (d₀ : ℝ)) ≤ Real.log 20 := by
      apply Real.log_le_log (div_pos (by linarith) (by linarith))
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2log9 : Real.log 20 ≤ 2 * Real.log (((N : ℝ) - 1) / ((N : ℝ) / 10)) := by
      have hge9 : (9 : ℝ) ≤ ((N : ℝ) - 1) / ((N : ℝ) / 10) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hlog9 : Real.log 9 ≤ Real.log (((N : ℝ) - 1) / ((N : ℝ) / 10)) := Real.log_le_log (by norm_num) hge9
      have h20_81 : Real.log 20 ≤ 2 * Real.log 9 := by
        rw [show (2 : ℝ) * Real.log 9 = Real.log (9 ^ 2) by rw [Real.log_pow]; ring]
        exact Real.log_le_log (by norm_num) (by norm_num)
      linarith
    have hnum_nn : 0 ≤ Real.log ((n₀ : ℝ) / (d₀ : ℝ)) := by
      have hd0_le : (d₀ : ℝ) ≤ (N : ℝ) / 10 := by
        have : d₀ * 10 ≤ N := Nat.div_mul_le_self N 10
        have h' : (d₀ : ℝ) * 10 ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      exact Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    calc γ₀ = Real.log ((n₀ : ℝ) / (d₀ : ℝ)) / Real.log (d₀ : ℝ) := rfl
      _ ≤ Real.log ((n₀ : ℝ) / (d₀ : ℝ)) / Real.log ((N : ℝ) / 10 - 1) :=
          div_le_div_of_nonneg_left hnum_nn hlog_den_pos hlog_d0_ge
      _ ≤ (2 * Real.log (((N : ℝ) - 1) / ((N : ℝ) / 10))) / Real.log ((N : ℝ) / 10 - 1) :=
          div_le_div_of_nonneg_right (le_trans hnum_le h2log9) hlog_den_pos.le
      _ = 2 * (Real.log (((N : ℝ) - 1) / ((N : ℝ) / 10)) / Real.log ((N : ℝ) / 10 - 1)) := by ring
      _ < 2 * (γ / 2) := by linarith
      _ = γ := by ring
  -- Bound (log t)^γ₀ ≤ (log t)^γ for t ≥ 3 (and handle t = 2 via constant factor C' = max C ...)
  let C' : ℝ := C * max 1 ((Real.log 2) ^ (γ₀ - γ))
  refine ⟨C', mul_pos hC_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun t ht => ?_⟩
  obtain ⟨r, k, hr1, hk1, hbw_M, hrec_M, hbec_M, hcorr_M, _, hm_ub⟩ := hgen t ht
  refine ⟨r, k, hr1, hk1, hbw_M, hrec_M, hbec_M, ⟨by linarith, hcorr_M⟩, ?_⟩
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hlogt_ge : Real.log 2 ≤ Real.log (t : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast ht)
  have hrpow_le : (Real.log (t : ℝ)) ^ γ₀ ≤ max 1 ((Real.log 2) ^ (γ₀ - γ)) * (Real.log (t : ℝ)) ^ γ := by
    have hsplit : (Real.log (t : ℝ)) ^ γ₀ = (Real.log (t : ℝ)) ^ (γ₀ - γ) * (Real.log (t : ℝ)) ^ γ := by
      rw [← Real.rpow_add hlogt_pos, sub_add_cancel]
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogt_pos.le _)
    have hdec : (Real.log (t : ℝ)) ^ (γ₀ - γ) ≤ (Real.log 2) ^ (γ₀ - γ) :=
      Real.rpow_le_rpow_of_nonpos log_two_pos hlogt_ge (by linarith)
    exact le_trans hdec (le_max_right _ _)
  calc ((r * n₀ ^ k : ℕ) : ℝ)
      ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ₀ := hm_ub
    _ ≤ C * (t : ℝ) * (max 1 ((Real.log 2) ^ (γ₀ - γ)) * (Real.log (t : ℝ)) ^ γ) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = C' * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by dsimp [C']; ring

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
