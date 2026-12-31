import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.ShearerStep
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.Prelim

/-!
# Theorem 2 (`thm:shearer-converse`): Master Inductive Shearer Converse and Drop-`i` Bound

Formalizes both parts of Theorem 2 in `main.tex`:
1. **Master Inductive Shearer Entropy Inequality**: For all `n ≥ 2`, `1 ≤ d ≤ n - 1`, `2 ≤ S ≤ n`,
   if `H(W_i | X, Z_{M_{i, B}}) = 0` for all `i ∈ [n]` and `B ∈ ([n] \ {i} choose d)`, then
   `∑_{e ∈ ([n] choose S)} H(Z_e | X) ≥ (a / (a - b)) H(W_{[n]} | X)`.
2. **Symmetric key-rate and Round-1 converses**: For every valid scheme on `K_K^{(S)}`,
   `R_1 ≥ a / (a - b)`, `∑_{e ⊆ H_C} H(Z_e) / L ≥ C(K - T, S) * S / (a - b)`,
   `R_Z ≥ S / (a - b)`, and `L⁻¹ ∑_{|e| = S} H(Z_e) ≥ C(K, S) * S / (a - b)`.

Also provides the reusable `H2Cond_complement_isPolymatroid` lemma for Drop-`i` / Keep-`i`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-! ### 1. Combinatorial Binomial Helpers -/

/-- `a(n, S) = C(n - 1, S - 1)`. -/
def aVal (n S : ℕ) : ℕ := Nat.choose (n - 1) (S - 1)

/-- `b(n, d, S) = C(n - d - 1, S - 1)` (`0` if `n - d < S`). -/
def bVal (n d S : ℕ) : ℕ := Nat.choose (n - d - 1) (S - 1)

lemma choose_strict_mono_left {a b k : ℕ} (hab : a < b) (hk1 : 1 ≤ k) (hkb : k ≤ b) :
    Nat.choose a k < Nat.choose b k := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hk_eq : k = (k - 1) + 1 := by omega
    by_cases hlt : a < b
    · by_cases hkb' : k ≤ b
      · have h1 := ih hlt hkb'
        have h2 : Nat.choose b k ≤ Nat.choose (b + 1) k := Nat.choose_le_choose k (Nat.le_succ b)
        omega
      · have hba : a < k := by omega
        rw [Nat.choose_eq_zero_of_lt hba]
        exact Nat.choose_pos hkb
    · have hab_eq : a = b := by omega
      subst hab_eq
      rw [hk_eq, Nat.choose_succ_succ]
      have hpos : 0 < Nat.choose a (k - 1) := Nat.choose_pos (by omega)
      rw [Nat.succ_eq_add_one]
      omega

lemma bVal_lt_aVal {n d S : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n - 1)
    (hS2 : 2 ≤ S) (hSn : S ≤ n) : bVal n d S < aVal n S :=
  choose_strict_mono_left (by omega) (by omega) (by omega)

lemma aVal_pos {n S : ℕ} (hS2 : 2 ≤ S) (hSn : S ≤ n) : 0 < aVal n S :=
  Nat.choose_pos (by omega)

/-- `(m + 1) * C(m, k) = (k + 1) * C(m + 1, k + 1)`. -/
lemma mul_choose_succ (m k : ℕ) :
    (m + 1) * Nat.choose m k = (k + 1) * Nat.choose (m + 1) (k + 1) := by
  have h := Nat.choose_mul (n := m + 1) (k := k + 1) (s := 1) (by omega)
  simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
  linarith

/-- `(n - 1) * a(n - 1, S) = (n - S) * a(n, S)`. -/
lemma aVal_pred_mul {n S : ℕ} (hn : 2 ≤ n) (hS2 : 2 ≤ S) (hSn : S ≤ n) :
    ((n - 1 : ℕ) : ℝ) * (aVal (n - 1) S : ℝ) = ((n - S : ℕ) : ℝ) * (aVal n S : ℝ) := by
  unfold aVal
  have hnat : (n - 1) * Nat.choose (n - 1 - 1) (S - 1) = (n - S) * Nat.choose (n - 1) (S - 1) := by
    by_cases hlt : S ≤ n - 1
    · have h1 := mul_choose_succ (n - 2) (n - S - 1)
      rw [show n - 2 + 1 = n - 1 by omega, show n - S - 1 + 1 = n - S by omega] at h1
      have hsym1 : Nat.choose (n - 2) (S - 1) = Nat.choose (n - 2) (n - S - 1) := by
        have := (Nat.choose_symm (show S - 1 ≤ n - 2 by omega)).symm
        rwa [show n - 2 - (S - 1) = n - S - 1 by omega] at this
      have hsym2 : Nat.choose (n - 1) (S - 1) = Nat.choose (n - 1) (n - S) := by
        have := (Nat.choose_symm (show S - 1 ≤ n - 1 by omega)).symm
        rwa [show n - 1 - (S - 1) = n - S by omega] at this
      rw [show n - 1 - 1 = n - 2 by omega, hsym1, hsym2]
      exact h1
    · have hEq : S = n := by omega
      subst hEq
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  exact_mod_cast hnat

/-- At `d = 1`, `a(n, S) / (a(n, S) - b(n, 1, S)) = (n - 1) / (S - 1)`. -/
lemma aVal_div_base {n S : ℕ} (hn : 2 ≤ n) (hS2 : 2 ≤ S) (hSn : S ≤ n) :
    (aVal n S : ℝ) / ((aVal n S : ℝ) - (bVal n 1 S : ℝ)) =
      (((n : ℝ) - 1) / ((S : ℝ) - 1)) := by
  have hsub : aVal n S - bVal n 1 S = Nat.choose (n - 2) (S - 2) := by
    unfold aVal bVal
    have h1 : n - 1 = (n - 2) + 1 := by omega
    have h2 : S - 1 = (S - 2) + 1 := by omega
    have h3 : n - 1 - 1 = n - 2 := by omega
    rw [h3, h1, h2, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    omega
  have hmul : (S - 1) * Nat.choose (n - 1) (S - 1) = (n - 1) * Nat.choose (n - 2) (S - 2) := by
    have := mul_choose_succ (n - 2) (S - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show S - 2 + 1 = S - 1 by omega] at this
    exact this.symm
  have hlt := bVal_lt_aVal hn le_rfl (by omega) hS2 hSn
  have hdiff : (aVal n S : ℝ) - (bVal n 1 S : ℝ) = (Nat.choose (n - 2) (S - 2) : ℝ) := by
    rw [← Nat.cast_sub (le_of_lt hlt), hsub]
  have hpos1 : (0 : ℝ) < (Nat.choose (n - 2) (S - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos2 : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (1 : ℝ) < (S : ℝ) := by exact_mod_cast (show 1 < S by omega)
    linarith
  rw [hdiff, div_eq_div_iff (ne_of_gt hpos1) (ne_of_gt hpos2)]
  have hmulR : ((S : ℝ) - 1) * (aVal n S : ℝ) = ((n : ℝ) - 1) * (Nat.choose (n - 2) (S - 2) : ℝ) := by
    have hS1 : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← hS1, ← hn1]
    exact_mod_cast hmul
  linarith

/-- Incidence count identity: `C(n - 1, S - 1) * C(n - S, d) = C(n - 1, d) * C(n - 1 - d, S - 1)`. -/
lemma choose_disjoint_symm {n d S : ℕ} (hS2 : 2 ≤ S) (hSn : S ≤ n) (_hdn : d ≤ n - 1) :
    Nat.choose (n - 1) (S - 1) * Nat.choose (n - S) d =
      Nat.choose (n - 1) d * Nat.choose (n - d - 1) (S - 1) := by
  have h1 := Nat.choose_mul (n := n - 1) (k := d + (S - 1)) (s := S - 1) (Nat.le_add_left _ _)
  have h2 := Nat.choose_mul (n := n - 1) (k := d + (S - 1)) (s := d) (Nat.le_add_right _ _)
  have ha : d + (S - 1) - (S - 1) = d := by omega
  have hb : d + (S - 1) - d = S - 1 := by omega
  have hc : n - 1 - (S - 1) = n - S := by omega
  have hd : n - 1 - d = n - d - 1 := by omega
  rw [ha, hc] at h1
  rw [hb, hd] at h2
  have hsym : Nat.choose (d + (S - 1)) (S - 1) = Nat.choose (d + (S - 1)) d := by
    have := (Nat.choose_symm (show S - 1 ≤ d + (S - 1) by omega)).symm
    rwa [ha] at this
  rw [hsym] at h1
  linarith

/-- For any `e ∈ ([n] choose S)` with `i ∈ e`, the number of `B ∈ ([n] \ {i} choose d)`
    disjoint from `e` is `C(n - S, d)`. -/
lemma card_disjoint_B {n d S : ℕ} (i : Fin n) (e : Finset (Fin n))
    (he_card : e.card = S) (hi : i ∈ e) :
    (((Finset.univ.erase i).powersetCard d).filter (fun B => Disjoint e B)).card =
      Nat.choose (n - S) d := by
  have hfilter : ((Finset.univ.erase i).powersetCard d).filter (fun B => Disjoint e B) =
      (Finset.univ \ e).powersetCard d := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨⟨_, hBcard⟩, hdisj⟩
      exact ⟨hdisj.symm, hBcard⟩
    · rintro ⟨hdisj, hBcard⟩
      refine ⟨⟨?_, hBcard⟩, hdisj.symm⟩
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ x⟩
      subst h
      exact Finset.disjoint_left.mp hdisj hx hi
  rw [hfilter, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ e),
      Finset.card_univ, Fintype.card_fin, he_card]

/-! ### 2. Theorem 2 Part 1: Master Inductive Shearer Entropy Inequality -/

/-- Edges of size `S` in `Fin n` containing `i`. -/
def incEdges (n S : ℕ) (i : Fin n) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard S).filter (fun e => i ∈ e)

/-- Edges of size `S` in `Fin n` containing `i` and meeting `B`: `M_{i, B}`. -/
def meetEdges (n S : ℕ) (i : Fin n) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (incEdges n S i).filter (fun e => ¬ Disjoint e B)

/-- Transport helper avoiding dependent-elimination failures. -/
lemma eqRec_apply {ι : Type*} {α : ι → Type*} (f : ∀ i, α i) {i j : ι} (h : i = j) :
    h ▸ f i = f j := by subst h; rfl

/-- Fast polymorphic reordering for conditional entropy (avoids `whnf` unfolding of `restrictTuple`). -/
lemma H2Cond_reord_3a {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist Ω) (f : Ω → α) (a : Ω → β) (b : Ω → γ) (c : Ω → δ) :
    H2Cond P f (fun ω => (a ω, (b ω, c ω))) = H2Cond P f (fun ω => (c ω, b ω, a ω)) := by
  apply le_antisymm
  · exact H2Cond_comp_right_le P f (fun ω => (a ω, (b ω, c ω))) (fun t => (t.2.2, t.2.1, t.1))
  · exact H2Cond_comp_right_le P f (fun ω => (c ω, b ω, a ω)) (fun t => (t.2.2, (t.2.1, t.1)))

lemma H2Cond_reord_3b {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist Ω) (f : Ω → α) (a : Ω → β) (b : Ω → γ) (c : Ω → δ) :
    H2Cond P f (fun ω => (a ω, (b ω, c ω))) = H2Cond P f (fun ω => (b ω, (a ω, c ω))) := by
  apply le_antisymm
  · exact H2Cond_comp_right_le P f (fun ω => (a ω, (b ω, c ω))) (fun t => (t.2.1, (t.1, t.2.2)))
  · exact H2Cond_comp_right_le P f (fun ω => (b ω, (a ω, c ω))) (fun t => (t.2.1, (t.1, t.2.2)))

lemma H2Cond_reord_3c {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist Ω) (f : Ω → α) (a : Ω → β) (b : Ω → γ) (c : Ω → δ) :
    H2Cond P f (fun ω => (a ω, (b ω, c ω))) = H2Cond P f (fun ω => (b ω, c ω, a ω)) := by
  apply le_antisymm
  · exact H2Cond_comp_right_le P f (fun ω => (a ω, (b ω, c ω))) (fun t => (t.2.1, t.2.2, t.1))
  · exact H2Cond_comp_right_le P f (fun ω => (b ω, c ω, a ω)) (fun t => (t.2.2, (t.1, t.2.1)))

/-- Helper: reindexing a `restrictTuple` along a bijection preserves conditional entropy. -/
lemma H2Cond_restrict_reindex {Ω γ ι₁ ι₂ : Type*} [Fintype Ω] [Fintype γ]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {α₁ : ι₁ → Type*} {α₂ : ι₂ → Type*} [∀ i, Fintype (α₁ i)] [∀ j, Fintype (α₂ j)]
    (P : ProbDist Ω) (g : Ω → γ)
    (f₁ : ∀ i, Ω → α₁ i) (f₂ : ∀ j, Ω → α₂ j)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (toFun : (∀ i : ↥S₁, α₁ i.1) → (∀ j : ↥S₂, α₂ j.1))
    (invFun : (∀ j : ↥S₂, α₂ j.1) → (∀ i : ↥S₁, α₁ i.1))
    (h1 : ∀ ω, toFun (restrictTuple f₁ S₁ ω) = restrictTuple f₂ S₂ ω)
    (h2 : ∀ ω, invFun (restrictTuple f₂ S₂ ω) = restrictTuple f₁ S₁ ω) :
    H2Cond P (restrictTuple f₁ S₁) g = H2Cond P (restrictTuple f₂ S₂) g := by
  apply le_antisymm
  · have hc : restrictTuple f₁ S₁ = invFun ∘ restrictTuple f₂ S₂ := funext fun ω => (h2 ω).symm
    rw [hc]; exact H2Cond_comp_left_le P (restrictTuple f₂ S₂) invFun g
  · have hc : restrictTuple f₂ S₂ = toFun ∘ restrictTuple f₁ S₁ := funext fun ω => (h1 ω).symm
    rw [hc]; exact H2Cond_comp_left_le P (restrictTuple f₁ S₁) toFun g

/-- Local Shearer sub-step (Eq. (10) of `main.tex`):
    `(a / (a - b)) * H(W_i | X) + H(Z_{E_i} | W_i, X) ≤ ∑_{e ∈ E_i} H(Z_e | X)`. -/
lemma shearer_local_step {n d S : ℕ} {Ω αX : Type*} [Fintype Ω] [Fintype αX]
    {αW : Fin n → Type*} [∀ i, Fintype (αW i)]
    {αZ : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) → Type*} [∀ e, Fintype (αZ e)]
    (P : ProbDist Ω) (W : ∀ i, Ω → αW i)
    (Z : ∀ e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))), Ω → αZ e)
    (X : Ω → αX)
    (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) (hS2 : 2 ≤ S) (hSn : S ≤ n)
    (i : Fin n)
    (hdec : ∀ B ∈ (Finset.univ.erase i).powersetCard d,
      H2Cond P (W i) (fun ω => (X ω,
        restrictTuple Z (Finset.univ.filter (fun e => e.1 ∈ meetEdges n S i B)) ω)) = 0) :
    ((aVal n S : ℝ) / ((aVal n S : ℝ) - (bVal n d S : ℝ))) * H2Cond P (W i) X +
      H2Cond P (restrictTuple Z (Finset.univ.filter (fun e => e.1 ∈ incEdges n S i)))
        (fun ω => (W i ω, X ω)) ≤
      ∑ e ∈ Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) =>
        e.1 ∈ incEdges n S i), H2Cond P (Z e) X := by
  let Ei := Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) =>
    e.1 ∈ incEdges n S i)
  let Bs := (Finset.univ.erase i).powersetCard d
  have hBs_card : Bs.card = Nat.choose (n - 1) d := by
    simp [Bs, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hBs_pos : (0 : ℝ) < (Bs.card : ℝ) := by
    rw [hBs_card]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let w : ↥Bs → ℝ := fun _ => (1 : ℝ) / (Bs.card : ℝ)
  have hw_nonneg : ∀ B : ↥Bs, 0 ≤ w B := fun _ => by positivity
  have hw_sum : ∑ B : ↥Bs, w B = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, ne_of_gt hBs_pos]
  let MB (B : ↥Bs) := Finset.univ.filter
    (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) => e.1 ∈ meetEdges n S i B.1)
  let loss : ↥Bs → ℝ := fun B => H2Cond P (restrictTuple Z (MB B)) (fun ω => (W i ω, X ω))
  let cost : ↥Bs → ℝ := fun B => ∑ e ∈ MB B, H2Cond P (Z e) X
  have hpt : ∀ B : ↥Bs, H2Cond P (W i) X + loss B ≤ cost B := by
    intro B
    have h0 := hdec B.1 B.2
    have h1 : H2Cond P (W i) X + loss B =
        H2Cond P (fun ω => (W i ω, restrictTuple Z (MB B) ω)) X := by
      have hc2 := H2Cond_pair_left P (restrictTuple Z (MB B)) (W i) X
      have hcomm : H2Cond P (fun ω => (W i ω, restrictTuple Z (MB B) ω)) X =
          H2Cond P (fun ω => (restrictTuple Z (MB B) ω, W i ω)) X := by
        unfold H2Cond; congr 1
        exact H2_eq_of_bij P _ _
          { toFun := fun t => ((t.1.2, t.1.1), t.2)
            invFun := fun t => ((t.1.2, t.1.1), t.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } (fun _ => rfl)
      dsimp only [loss]; linarith
    have h2 : H2Cond P (fun ω => (W i ω, restrictTuple Z (MB B) ω)) X =
        H2Cond P (restrictTuple Z (MB B)) X := by
      have hc := H2Cond_pair_left P (W i) (restrictTuple Z (MB B)) X
      have hsw : H2Cond P (W i) (fun ω => (restrictTuple Z (MB B) ω, X ω)) = 0 := by
        have : H2Cond P (W i) (fun ω => (restrictTuple Z (MB B) ω, X ω)) =
            H2Cond P (W i) (fun ω => (X ω, restrictTuple Z (MB B) ω)) := by
          unfold H2Cond
          have ha := H2_eq_of_bij P (fun ω => (W i ω, (restrictTuple Z (MB B) ω, X ω)))
            (fun ω => (W i ω, (X ω, restrictTuple Z (MB B) ω)))
            (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) (fun _ => rfl)
          have hb := H2_pair_comm P (restrictTuple Z (MB B)) X
          rw [ha, hb]
        rw [this]; exact h0
      linarith
    have h3 : H2Cond P (restrictTuple Z (MB B)) X ≤ cost B :=
      H2Cond_restrict_le_sum P Z X (MB B)
    linarith
  have hcov_frac : ∀ e ∈ Ei,
      (∑ B : ↥Bs, if e ∈ MB B then w B else 0) =
        ((aVal n S : ℝ) - (bVal n d S : ℝ)) / (aVal n S : ℝ) := by
    intro e he
    have he_inc : e.1 ∈ incEdges n S i := (Finset.mem_filter.mp he).2
    have he_card : e.1.card = S := (Finset.mem_powersetCard.mp e.2).2
    have hi_e : i ∈ e.1 := (Finset.mem_filter.mp he_inc).2
    have hdisj_card := card_disjoint_B (d := d) i e.1 he_card hi_e
    have hmeet_card : (Bs.filter (fun B => ¬ Disjoint e.1 B)).card =
        Nat.choose (n - 1) d - Nat.choose (n - S) d := by
      have hpart : (Bs.filter (fun B => Disjoint e.1 B)).card +
          (Bs.filter (fun B => ¬ Disjoint e.1 B)).card = Bs.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext B; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hdisj_card, hBs_card] at hpart
      omega
    have hsum_ite : (∑ B : ↥Bs, if e ∈ MB B then w B else 0) =
        ((Bs.filter (fun B => ¬ Disjoint e.1 B)).card : ℝ) / (Bs.card : ℝ) := by
      have hiff : ∀ B : ↥Bs, (e ∈ MB B) ↔ ¬ Disjoint e.1 B.1 := by
        intro B; simp [MB, meetEdges, he_inc]
      simp_rw [hiff, w]
      rw [← Finset.sum_filter]
      have hcard_f : (Finset.univ.filter (fun B : ↥Bs => ¬ Disjoint e.1 B.1)).card =
          (Bs.filter (fun B => ¬ Disjoint e.1 B)).card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort Bs]
      rw [Finset.sum_const, hcard_f, nsmul_eq_mul, mul_one_div]
    rw [hsum_ite, hmeet_card, hBs_card]
    have hdisj_le : Nat.choose (n - S) d ≤ Nat.choose (n - 1) d :=
      Nat.choose_le_choose d (by omega)
    have ha_pos : (0 : ℝ) < (aVal n S : ℝ) := Nat.cast_pos.mpr (aVal_pos hS2 hSn)
    have hBs_pos' : (0 : ℝ) < (Nat.choose (n - 1) d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [Nat.cast_sub hdisj_le, div_eq_div_iff (ne_of_gt hBs_pos') (ne_of_gt ha_pos)]
    have hsym := choose_disjoint_symm hS2 hSn hdn
    have hsymR : (aVal n S : ℝ) * (Nat.choose (n - S) d : ℝ) =
        (Nat.choose (n - 1) d : ℝ) * (bVal n d S : ℝ) := by
      unfold aVal bVal; exact_mod_cast hsym
    linarith
  have hcover : (((aVal n S : ℝ) - (bVal n d S : ℝ)) / (aVal n S : ℝ)) *
      H2Cond P (restrictTuple Z Ei) (fun ω => (W i ω, X ω)) ≤ ∑ B : ↥Bs, w B * loss B := by
    let eqv : ↥Ei ≃ Fin Ei.card := Fintype.equivFinOfCardEq (Fintype.card_coe Ei)
    let Z' : ∀ j : Fin Ei.card, Ω → αZ (eqv.symm j).1 := fun j => Z (eqv.symm j).1
    let hpoly := H2Cond_isPolymatroid P Z' (fun ω => (W i ω, X ω))
    let SB (B : ↥Bs) : Finset (Fin Ei.card) :=
      Finset.univ.filter (fun j => (eqv.symm j).1 ∈ MB B)
    have hcov_j : ∀ j : Fin Ei.card,
        (((aVal n S : ℝ) - (bVal n d S : ℝ)) / (aVal n S : ℝ)) ≤
          ∑ B : ↥Bs, if j ∈ SB B then w B else 0 := by
      intro j
      have he : (eqv.symm j).1 ∈ Ei := (eqv.symm j).2
      have h1 := hcov_frac (eqv.symm j).1 he
      have hiff : ∀ B : ↥Bs, (j ∈ SB B) ↔ ((eqv.symm j).1 ∈ MB B) := fun B => by simp [SB]
      simp_rw [hiff]
      exact le_of_eq h1.symm
    have hsh := polymatroid_shearer_weighted hpoly SB w hw_nonneg _ hcov_j
    have huniv : H2Cond P (restrictTuple Z' Finset.univ) (fun ω => (W i ω, X ω)) =
        H2Cond P (restrictTuple Z Ei) (fun ω => (W i ω, X ω)) :=
      H2Cond_restrict_reindex P (fun ω => (W i ω, X ω)) Z' Z Finset.univ Ei
        (fun f e => (congrArg Subtype.val (Equiv.symm_apply_apply eqv e)) ▸ f ⟨eqv e, Finset.mem_univ _⟩)
        (fun g j => g (eqv.symm j.1))
        (fun ω => by
          funext e; dsimp [restrictTuple, Z']
          exact eqRec_apply (fun x => Z x ω) (congrArg Subtype.val (Equiv.symm_apply_apply eqv e)))
        (fun ω => by funext j; rfl)
    have hSB_eq : ∀ B : ↥Bs,
        H2Cond P (restrictTuple Z' (SB B)) (fun ω => (W i ω, X ω)) = loss B := fun B =>
      H2Cond_restrict_reindex P (fun ω => (W i ω, X ω)) Z' Z (SB B) (MB B)
        (fun f e =>
          have heEi : e.1 ∈ Ei := by
            have hm := (Finset.mem_filter.mp e.2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).1⟩
          have hmem : eqv ⟨e.1, heEi⟩ ∈ SB B := by simp [SB, Equiv.symm_apply_apply, e.2]
          (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, heEi⟩)) ▸ f ⟨eqv ⟨e.1, heEi⟩, hmem⟩)
        (fun g j => g ⟨(eqv.symm j.1).1, (Finset.mem_filter.mp j.2).2⟩)
        (fun ω => by
          funext e; dsimp [restrictTuple, Z']
          have heEi : e.1 ∈ Ei := by
            have hm := (Finset.mem_filter.mp e.2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).1⟩
          exact eqRec_apply (fun x => Z x ω) (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, heEi⟩)))
        (fun ω => by funext j; rfl)
    rw [huniv] at hsh
    simp_rw [hSB_eq] at hsh
    exact hsh
  have hcost : ∑ B : ↥Bs, w B * cost B =
      (((aVal n S : ℝ) - (bVal n d S : ℝ)) / (aVal n S : ℝ)) *
        ∑ e ∈ Ei, H2Cond P (Z e) X := by
    have h1 : ∑ B : ↥Bs, w B * cost B =
        ∑ B : ↥Bs, ∑ e ∈ Ei, if e ∈ MB B then w B * H2Cond P (Z e) X else 0 := by
      refine Finset.sum_congr rfl fun B _ => ?_
      dsimp only [cost]
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hsub : Ei.filter (fun e => e ∈ MB B) = MB B := by
        ext e
        simp only [Finset.mem_filter, Ei, MB, meetEdges]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨⟨Finset.mem_univ _, h.2.1⟩, h⟩
      rw [hsub]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have h2 : (∑ B : ↥Bs, if e ∈ MB B then w B * H2Cond P (Z e) X else 0) =
        (∑ B : ↥Bs, if e ∈ MB B then w B else 0) * H2Cond P (Z e) X := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
    rw [h2, hcov_frac e he]
  exact shearer_local_from_cover w loss cost
    (Nat.cast_nonneg _) (by exact_mod_cast bVal_lt_aVal hn hd1 hdn hS2 hSn)
    hw_nonneg hw_sum hpt hcover hcost

/-- Special case `S = n` of the Master Inductive Shearer Entropy Inequality. -/
lemma thm_shearer_master_eq_n {d n : ℕ} {Ω αX : Type*} [Fintype Ω] [Fintype αX]
    {αW : Fin n → Type*} [∀ i, Fintype (αW i)]
    {αZ : ↥(Finset.univ.powersetCard n : Finset (Finset (Fin n))) → Type*} [∀ e, Fintype (αZ e)]
    (P : ProbDist Ω) (W : ∀ i, Ω → αW i)
    (Z : ∀ e : ↥(Finset.univ.powersetCard n : Finset (Finset (Fin n))), Ω → αZ e)
    (X : Ω → αX)
    (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) (hn : 2 ≤ n)
    (hdec : ∀ (i : Fin n) (B : Finset (Fin n)), B ∈ (Finset.univ.erase i).powersetCard d →
      H2Cond P (W i) (fun ω => (X ω,
        restrictTuple Z (Finset.univ.filter (fun e => e.1 ∈ meetEdges n n i B)) ω)) = 0) :
    ((aVal n n : ℝ) / ((aVal n n : ℝ) - (bVal n d n : ℝ))) *
      H2Cond P (restrictTuple W Finset.univ) X ≤
      ∑ e : ↥(Finset.univ.powersetCard n : Finset (Finset (Fin n))), H2Cond P (Z e) X := by
  have ha1 : aVal n n = 1 := by unfold aVal; exact Nat.choose_self (n - 1)
  have hb0 : bVal n d n = 0 := by unfold bVal; exact Nat.choose_eq_zero_of_lt (by omega)
  rw [ha1, hb0]
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero, div_one, one_mul]
  let eAll : ↥(Finset.univ.powersetCard n : Finset (Finset (Fin n))) :=
    ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, by simp⟩⟩
  have huniq : ∀ e : ↥(Finset.univ.powersetCard n : Finset (Finset (Fin n))), e = eAll := fun e =>
    Subtype.ext (Finset.eq_univ_of_card e.1 (by simpa using (Finset.mem_powersetCard.mp e.2).2))
  have hdet_i : ∀ i : Fin n, H2Cond P (W i) (fun ω => (Z eAll ω, X ω)) = 0 := by
    intro i
    have herase : d ≤ (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq herase
    have h0 := hdec i B (Finset.mem_powersetCard.mpr ⟨hB_sub, hB_card⟩)
    let proj : αZ eAll × αX →
        αX × (∀ e : ↥(Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard n : Finset (Finset (Fin n))) =>
          e.1 ∈ meetEdges n n i B)), αZ e.1) :=
      fun p => (p.2, fun e => (huniq e.1).symm ▸ p.1)
    have hcomp : (fun ω => (X ω, restrictTuple Z (Finset.univ.filter (fun e => e.1 ∈ meetEdges n n i B)) ω)) =
        proj ∘ (fun ω => (Z eAll ω, X ω)) := by
      funext ω; ext e
      · rfl
      · dsimp [proj, restrictTuple]
        exact (eqRec_apply (fun x => Z x ω) (huniq e.1).symm).symm
    have hle := H2Cond_comp_right_le P (W i) (fun ω => (Z eAll ω, X ω)) proj
    have hge := H2Cond_nonneg P (W i) (fun ω => (Z eAll ω, X ω))
    rw [← hcomp] at hle; linarith
  have hdet_all : H2Cond P (restrictTuple W Finset.univ) (fun ω => (Z eAll ω, X ω)) = 0 := by
    have h1 := H2Cond_restrict_le_sum P W (fun ω => (Z eAll ω, X ω)) Finset.univ
    have h2 : ∑ i ∈ (Finset.univ : Finset (Fin n)), H2Cond P (W i) (fun ω => (Z eAll ω, X ω)) = 0 :=
      Finset.sum_eq_zero fun i _ => hdet_i i
    have hge := H2Cond_nonneg P (restrictTuple W Finset.univ) (fun ω => (Z eAll ω, X ω))
    linarith
  have hle := H2Cond_le_of_zero_pair P (restrictTuple W Finset.univ) (Z eAll) X hdet_all
  have hsum_ge : H2Cond P (Z eAll) X ≤ ∑ e, H2Cond P (Z e) X :=
    Finset.single_le_sum (fun e _ => H2Cond_nonneg P (Z e) X) (Finset.mem_univ eAll)
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 2 Part 1 (`thm:shearer-converse`)**: Master Inductive Shearer Entropy Inequality. -/
theorem thm_shearer_master_inequality :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (n S : ℕ) {Ω αX : Type} [Fintype Ω] [Fintype αX]
      {αW : Fin n → Type} [∀ i, Fintype (αW i)]
      {αZ : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) → Type} [∀ e, Fintype (αZ e)]
      (P : ProbDist Ω) (W : ∀ i, Ω → αW i)
      (Z : ∀ e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))), Ω → αZ e)
      (X : Ω → αX),
      2 ≤ n → d ≤ n - 1 → 2 ≤ S → S ≤ n →
      (∀ (i : Fin n) (B : Finset (Fin n)), B ∈ (Finset.univ.erase i).powersetCard d →
        H2Cond P (W i) (fun ω => (X ω,
          restrictTuple Z (Finset.univ.filter (fun e => e.1 ∈ meetEdges n S i B)) ω)) = 0) →
      ((aVal n S : ℝ) / ((aVal n S : ℝ) - (bVal n d S : ℝ))) *
        H2Cond P (restrictTuple W Finset.univ) X ≤
        ∑ e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))), H2Cond P (Z e) X := by
  intro d hd
  induction d with
  | zero => omega
  | succ d' ih =>
    intro n S Ω αX _ _ αW _ αZ _ P W Z X hn hdn hS2 hSn hdec
    by_cases hSeq : S = n
    · subst hSeq; exact thm_shearer_master_eq_n P W Z X (by omega) hdn hn hdec
    have hSlt : S < n := lt_of_le_of_ne hSn hSeq
    let Wtot := H2Cond P (restrictTuple W Finset.univ) X
    let Ztot := ∑ e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))), H2Cond P (Z e) X
    let wv : Fin n → ℝ := fun i => H2Cond P (W i) X
    let pv : Fin n → ℝ := fun i =>
      ∑ e ∈ Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) =>
        e.1 ∈ incEdges n S i), H2Cond P (Z e) X
    let zv : Fin n → ℝ := fun i =>
      H2Cond P (restrictTuple Z (Finset.univ.filter (fun e => e.1 ∈ incEdges n S i)))
        (fun ω => (W i ω, X ω))
    have hsum_p : ∑ i : Fin n, pv i = (S : ℝ) * Ztot := by
      dsimp only [pv, Ztot]
      have h1 : ∀ i : Fin n,
          (∑ e ∈ Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) =>
            e.1 ∈ incEdges n S i), H2Cond P (Z e) X) =
          ∑ e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))),
            if i ∈ e.1 then H2Cond P (Z e) X else 0 := by
        intro i
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e; simp [incEdges]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Fin n => i ∈ e.1)).card = S := by
        have : Finset.univ.filter (fun i : Fin n => i ∈ e.1) = e.1 := by ext x; simp
        rw [this]; exact (Finset.mem_powersetCard.mp e.2).2
      rw [hcard]
    have hsub_w : Wtot ≤ ∑ i : Fin n, wv i :=
      H2Cond_restrict_le_sum P W X Finset.univ
    have hlocal : ∀ i : Fin n,
        ((aVal n S : ℝ) / ((aVal n S : ℝ) - (bVal n (d' + 1) S : ℝ))) * wv i + zv i ≤ pv i :=
      fun i => shearer_local_step P W Z X hn (by omega) hdn hS2 hSn i (hdec i)
    have hq_ge : (1 : ℝ) ≤ (aVal n S : ℝ) / ((aVal n S : ℝ) - (bVal n (d' + 1) S : ℝ)) := by
      have hlt : (bVal n (d' + 1) S : ℝ) < (aVal n S : ℝ) :=
        by exact_mod_cast bVal_lt_aVal hn (by omega) hdn hS2 hSn
      rw [one_le_div (sub_pos.mpr hlt)]
      have hb0 : (0 : ℝ) ≤ (bVal n (d' + 1) S : ℝ) := Nat.cast_nonneg _
      linarith
    have hchain_i : ∀ i : Fin n,
        Wtot - wv i - zv i ≤
          H2Cond P (restrictTuple W (Finset.univ.erase i))
            (fun ω => (X ω, W i ω,
              restrictTuple Z (Finset.univ.filter (fun e => e.1 ∈ incEdges n S i)) ω)) := by
      intro i
      let Ei := Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) =>
        e.1 ∈ incEdges n S i)
      have hsplit : Wtot = wv i + H2Cond P (restrictTuple W (Finset.univ.erase i)) (fun ω => (W i ω, X ω)) := by
        dsimp only [Wtot, wv]
        have heq : H2Cond P (restrictTuple W Finset.univ) X =
            H2Cond P (fun ω => (restrictTuple W (Finset.univ.erase i) ω, W i ω)) X := by
          let toP : (∀ j : ↥(Finset.univ : Finset (Fin n)), αW j.1) →
              ((∀ j : ↥(Finset.univ.erase i), αW j.1) × αW i) :=
            fun f => (fun j => f ⟨j.1, Finset.mem_univ _⟩, f ⟨i, Finset.mem_univ _⟩)
          let fromP : ((∀ j : ↥(Finset.univ.erase i), αW j.1) × αW i) →
              (∀ j : ↥(Finset.univ : Finset (Fin n)), αW j.1) :=
            fun p j => if h : j.1 = i then h.symm ▸ p.2
                       else p.1 ⟨j.1, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
          apply le_antisymm
          · have hc : restrictTuple W Finset.univ =
                fromP ∘ (fun ω => (restrictTuple W (Finset.univ.erase i) ω, W i ω)) := by
              funext ω j; cases j with | mk v hv =>
              dsimp [fromP, restrictTuple]; split_ifs with h
              · subst h; rfl
              · rfl
            rw [hc]; exact H2Cond_comp_left_le P _ fromP X
          · exact H2Cond_comp_left_le P (restrictTuple W Finset.univ) toP X
        rw [heq, H2Cond_pair_left]
      have hadd : H2Cond P (restrictTuple W (Finset.univ.erase i)) (fun ω => (W i ω, X ω)) ≤
          zv i + H2Cond P (restrictTuple W (Finset.univ.erase i))
            (fun ω => (X ω, W i ω, restrictTuple Z Ei ω)) := by
        have hc := H2Cond_pair_left P (restrictTuple W (Finset.univ.erase i))
          (restrictTuple Z Ei) (fun ω => (W i ω, X ω))
        have hle1 : H2Cond P (restrictTuple W (Finset.univ.erase i)) (fun ω => (W i ω, X ω)) ≤
            H2Cond P (fun ω => (restrictTuple W (Finset.univ.erase i) ω, restrictTuple Z Ei ω))
              (fun ω => (W i ω, X ω)) :=
          H2Cond_comp_left_le P
            (fun ω => (restrictTuple W (Finset.univ.erase i) ω, restrictTuple Z Ei ω))
            Prod.fst (fun ω => (W i ω, X ω))
        have hreord : H2Cond P (restrictTuple W (Finset.univ.erase i))
            (fun ω => (restrictTuple Z Ei ω, (W i ω, X ω))) =
            H2Cond P (restrictTuple W (Finset.univ.erase i))
              (fun ω => (X ω, W i ω, restrictTuple Z Ei ω)) :=
          H2Cond_reord_3a P (restrictTuple W (Finset.univ.erase i)) (restrictTuple Z Ei) (W i) X
        dsimp only [zv]; linarith
      linarith
    cases d' with
    | zero =>
      have hres : ∀ i : Fin n, Wtot - wv i - zv i ≤ 0 * (Ztot - pv i) := by
        intro i
        rw [zero_mul]
        have hch := hchain_i i
        let Ei := Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) =>
          e.1 ∈ incEdges n S i)
        have hdet_rest : H2Cond P (restrictTuple W (Finset.univ.erase i))
            (fun ω => (X ω, W i ω, restrictTuple Z Ei ω)) = 0 := by
          have h1 := H2Cond_restrict_le_sum P W
            (fun ω => (X ω, W i ω, restrictTuple Z Ei ω)) (Finset.univ.erase i)
          have hge := H2Cond_nonneg P (restrictTuple W (Finset.univ.erase i))
            (fun ω => (X ω, W i ω, restrictTuple Z Ei ω))
          have hterm : ∀ j ∈ Finset.univ.erase i,
              H2Cond P (W j) (fun ω => (X ω, W i ω, restrictTuple Z Ei ω)) = 0 := by
            intro j hj
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hB : ({i} : Finset (Fin n)) ∈ (Finset.univ.erase j).powersetCard 1 :=
              Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr
                (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩), Finset.card_singleton i⟩
            have h0 := hdec j {i} hB
            let proj : (αX × αW i × (∀ e : ↥Ei, αZ e.1)) →
                (αX × (∀ e : ↥(Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) =>
                  e.1 ∈ meetEdges n S j {i})), αZ e.1)) :=
              fun p => (p.1, fun e => p.2.2 ⟨e.1, by
                have hm := (Finset.mem_filter.mp e.2).2
                have hnd := (Finset.mem_filter.mp hm).2
                have hi_e : i ∈ e.1.1 := by simpa [Finset.disjoint_singleton_right] using hnd
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨e.1.2, hi_e⟩⟩⟩)
            have hle := H2Cond_comp_right_le P (W j)
              (fun ω => (X ω, W i ω, restrictTuple Z Ei ω)) proj
            have hgej := H2Cond_nonneg P (W j) (fun ω => (X ω, W i ω, restrictTuple Z Ei ω))
            change H2Cond P (W j) (fun ω => (X ω, W i ω, restrictTuple Z Ei ω)) ≤
              H2Cond P (W j) (fun ω => (X ω, restrictTuple Z (Finset.univ.filter (fun e => e.1 ∈ meetEdges n S j {i})) ω)) at hle
            linarith
          have hsum0 : ∑ j ∈ Finset.univ.erase i,
              H2Cond P (W j) (fun ω => (X ω, W i ω, restrictTuple Z Ei ω)) = 0 :=
            Finset.sum_eq_zero hterm
          linarith
        linarith
      have hbal : ((S : ℝ) + 0 * ((n : ℝ) - (S : ℝ))) *
          ((aVal n S : ℝ) / ((aVal n S : ℝ) - (bVal n 1 S : ℝ))) =
          (n : ℝ) + ((aVal n S : ℝ) / ((aVal n S : ℝ) - (bVal n 1 S : ℝ))) - 1 := by
        rw [aVal_div_base hn hS2 hSn]
        exact shearer_balanced_base (by exact_mod_cast (show 1 < S by omega))
      exact shearer_master_step wv pv zv (by positivity) (by exact_mod_cast hSn)
        le_rfl hq_ge hbal hsum_p hsub_w hlocal hres
    | succ d'' =>
      have hnd1 : 2 ≤ n - 1 := by omega
      have hdd : d'' + 1 ≤ (n - 1) - 1 := by omega
      have hSn1 : S ≤ n - 1 := by omega
      have ha'_pos : (0 : ℝ) < (aVal (n - 1) S : ℝ) := Nat.cast_pos.mpr (aVal_pos hS2 hSn1)
      have hb_eq : bVal (n - 1) (d'' + 1) S = bVal n (d'' + 2) S := by
        unfold bVal; congr 1; omega
      have hlt' : (bVal n (d'' + 2) S : ℝ) < (aVal (n - 1) S : ℝ) := by
        rw [← hb_eq]; exact_mod_cast bVal_lt_aVal hnd1 (by omega) hdd hS2 hSn1
      let cval : ℝ := ((aVal (n - 1) S : ℝ) - (bVal n (d'' + 2) S : ℝ)) / (aVal (n - 1) S : ℝ)
      have hc_nonneg : 0 ≤ cval := div_nonneg (sub_nonneg.mpr hlt'.le) ha'_pos.le
      have hres : ∀ i : Fin n, Wtot - wv i - zv i ≤ cval * (Ztot - pv i) := by
        intro i
        have hch := hchain_i i
        let Ei := Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) =>
          e.1 ∈ incEdges n S i)
        have hcard_er : Fintype.card ↥(Finset.univ.erase i) = n - 1 := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
        let emb : Fin (n - 1) ≃ ↥(Finset.univ.erase i) := (Fintype.equivFinOfCardEq hcard_er).symm
        let liftEdge : Finset (Fin (n - 1)) → Finset (Fin n) :=
          fun e' => e'.image (fun j => (emb j).1)
        have hlift_inj : Function.Injective (fun j : Fin (n - 1) => (emb j).1) :=
          Subtype.val_injective.comp emb.injective
        have hlift_card : ∀ e' : Finset (Fin (n - 1)), (liftEdge e').card = e'.card :=
          fun e' => Finset.card_image_of_injective e' hlift_inj
        have hlift_mem : ∀ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))),
            liftEdge e'.1 ∈ (Finset.univ.powersetCard S : Finset (Finset (Fin n))) :=
          fun e' => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [hlift_card, (Finset.mem_powersetCard.mp e'.2).2]⟩
        let W' : ∀ j : Fin (n - 1), Ω → αW (emb j).1 := fun j => W (emb j).1
        let Z' : ∀ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))),
            Ω → αZ ⟨liftEdge e'.1, hlift_mem e'⟩ := fun e' => Z ⟨liftEdge e'.1, hlift_mem e'⟩
        let αX' : Type _ := αX × αW i × (∀ e : ↥Ei, αZ e.1)
        let X' : Ω → αX' := fun ω => (X ω, W i ω, restrictTuple Z Ei ω)
        have hdec' : ∀ (j : Fin (n - 1)) (B' : Finset (Fin (n - 1))),
            B' ∈ (Finset.univ.erase j).powersetCard (d'' + 1) →
            H2Cond P (W' j) (fun ω => (X' ω,
              restrictTuple Z' (Finset.univ.filter (fun e' => e'.1 ∈ meetEdges (n - 1) S j B')) ω)) = 0 := by
          intro j B' hB'
          have hB'_card := (Finset.mem_powersetCard.mp hB').2
          have hB'_sub := (Finset.mem_powersetCard.mp hB').1
          let B : Finset (Fin n) := insert i (liftEdge B')
          have hi_not_lift : i ∉ liftEdge B' := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
            exact (Finset.mem_erase.mp (emb k).2).1 hk
          have hj_not_B : (emb j).1 ∉ B := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact (Finset.mem_erase.mp (emb j).2).1 h1
            · rcases Finset.mem_image.mp h2 with ⟨k, hk, heq⟩
              have hkj : k = j := hlift_inj heq
              subst hkj
              exact (Finset.mem_erase.mp (hB'_sub hk)).1 rfl
          have hB_mem : B ∈ (Finset.univ.erase (emb j).1).powersetCard (d'' + 2) := by
            refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
            · intro x hx
              exact Finset.mem_erase.mpr ⟨fun h => hj_not_B (h ▸ hx), Finset.mem_univ _⟩
            · rw [Finset.card_insert_of_notMem hi_not_lift, hlift_card, hB'_card]
          have h0 := hdec (emb j).1 B hB_mem
          let proj : ((αX × αW i × (∀ e : ↥Ei, αZ e.1)) ×
              (∀ e' : ↥(Finset.univ.filter (fun e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))) =>
                e'.1 ∈ meetEdges (n - 1) S j B')), αZ ⟨liftEdge e'.1.1, hlift_mem e'.1⟩)) →
              (αX × (∀ e : ↥(Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n))) =>
                e.1 ∈ meetEdges n S (emb j).1 B)), αZ e.1)) :=
            fun p => (p.1.1, fun e =>
              if hi_e : i ∈ e.1.1 then
                p.1.2.2 ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨e.1.2, hi_e⟩⟩⟩
              else
                let e' : Finset (Fin (n - 1)) := Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1)
                have hlift_eq : liftEdge e' = e.1.1 := by
                  ext x
                  simp only [liftEdge, Finset.mem_image, e', Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨k, hk, rfl⟩; exact hk
                  · intro hx
                    have hxi : x ≠ i := fun h => hi_e (h ▸ hx)
                    exact ⟨emb.symm ⟨x, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩⟩,
                      by simpa using hx, by simp⟩
                have he'_mem : e' ∈ (Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))) := by
                  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
                  have := hlift_card e'
                  rw [hlift_eq, (Finset.mem_powersetCard.mp e.1.2).2] at this
                  exact this.symm
                have he'_meet : (⟨e', he'_mem⟩ : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1))))) ∈
                    Finset.univ.filter (fun e' => e'.1 ∈ meetEdges (n - 1) S j B') := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
                  · exact Finset.mem_filter.mpr ⟨he'_mem, by
                      simp only [e', Finset.mem_filter, Finset.mem_univ, true_and]
                      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).1).2⟩
                  · rw [Finset.not_disjoint_iff]
                    have hnd := (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).2
                    rcases Finset.not_disjoint_iff.mp hnd with ⟨x, hxe, hxB⟩
                    rcases Finset.mem_insert.mp hxB with rfl | hxB'
                    · exact absurd hxe hi_e
                    · rcases Finset.mem_image.mp hxB' with ⟨k, hkB', rfl⟩
                      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩, hkB'⟩
                have heq : (⟨liftEdge e', hlift_mem ⟨e', he'_mem⟩⟩ :
                    ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n)))) = e.1 :=
                  Subtype.ext hlift_eq
                heq ▸ p.2 ⟨⟨e', he'_mem⟩, he'_meet⟩)
          have hcomp : (fun ω => (X ω, restrictTuple Z (Finset.univ.filter (fun e => e.1 ∈ meetEdges n S (emb j).1 B)) ω)) =
              proj ∘ (fun ω => (X' ω, restrictTuple Z' (Finset.univ.filter (fun e' => e'.1 ∈ meetEdges (n - 1) S j B')) ω)) := by
            funext ω; ext e
            · rfl
            · dsimp [proj, restrictTuple, X', Z']
              by_cases hi_e : i ∈ e.1.1
              · simp [hi_e]
              · simp only [hi_e, ↓reduceDIte]
                have hlift_eq : liftEdge (Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1)) = e.1.1 := by
                  ext x
                  simp only [liftEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨k, hk, rfl⟩; exact hk
                  · intro hx
                    have hxi : x ≠ i := fun h => hi_e (h ▸ hx)
                    exact ⟨emb.symm ⟨x, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩⟩,
                      by simpa using hx, by simp⟩
                have he'_mem : Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1) ∈
                    (Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))) := by
                  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
                  have h1 := hlift_card (Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1))
                  rw [hlift_eq, (Finset.mem_powersetCard.mp e.1.2).2] at h1
                  exact h1.symm
                have heq : (⟨liftEdge (Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1)),
                    hlift_mem ⟨Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1), he'_mem⟩⟩ :
                    ↥(Finset.univ.powersetCard S : Finset (Finset (Fin n)))) = e.1 :=
                  Subtype.ext hlift_eq
                exact (eqRec_apply (fun x => Z x ω) heq).symm
          have hle := H2Cond_comp_right_le P (W' j)
            (fun ω => (X' ω, restrictTuple Z' (Finset.univ.filter (fun e' => e'.1 ∈ meetEdges (n - 1) S j B')) ω)) proj
          have hge := H2Cond_nonneg P (W' j)
            (fun ω => (X' ω, restrictTuple Z' (Finset.univ.filter (fun e' => e'.1 ∈ meetEdges (n - 1) S j B')) ω))
          rw [← hcomp] at hle
          exact le_antisymm (by linarith) hge
        have hIH := @ih (by omega) (n - 1) S Ω αX' _ _ (fun j => αW (emb j).1) _
          (fun e' => αZ ⟨liftEdge e'.1, hlift_mem e'⟩) _ P W' Z' X' hnd1 hdd hS2 hSn1 hdec'
        rw [hb_eq] at hIH
        have hWeq : H2Cond P (restrictTuple W' Finset.univ) X' =
            H2Cond P (restrictTuple W (Finset.univ.erase i)) X' := by
          let φ₁ : (∀ j : ↥(Finset.univ : Finset (Fin (n - 1))), αW (emb j.1).1) →
              (∀ j : ↥(Finset.univ.erase i), αW j.1) :=
            fun f j => (congrArg Subtype.val (Equiv.apply_symm_apply emb j)) ▸ f ⟨emb.symm j, Finset.mem_univ _⟩
          let φ₂ : (∀ j : ↥(Finset.univ.erase i), αW j.1) →
              (∀ j : ↥(Finset.univ : Finset (Fin (n - 1))), αW (emb j.1).1) :=
            fun g j => g (emb j.1)
          apply le_antisymm
          · have hc : restrictTuple W' Finset.univ = φ₂ ∘ restrictTuple W (Finset.univ.erase i) := rfl
            rw [hc]; exact H2Cond_comp_left_le P (restrictTuple W (Finset.univ.erase i)) φ₂ X'
          · have hc : restrictTuple W (Finset.univ.erase i) = φ₁ ∘ restrictTuple W' Finset.univ := by
              funext ω j; dsimp [φ₁, restrictTuple, W']
              exact (eqRec_apply (fun x => W x ω) (congrArg Subtype.val (Equiv.apply_symm_apply emb j))).symm
            rw [hc]; exact H2Cond_comp_left_le P (restrictTuple W' Finset.univ) φ₁ X'
        have hZle : (∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))),
            H2Cond P (Z' e') X') ≤ Ztot - pv i := by
          have h1 : (∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))),
              H2Cond P (Z' e') X') ≤
              ∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))),
                H2Cond P (Z ⟨liftEdge e'.1, hlift_mem e'⟩) X :=
            Finset.sum_le_sum fun e' _ =>
              H2Cond_comp_right_le P (Z ⟨liftEdge e'.1, hlift_mem e'⟩) X' Prod.fst
          have h2 : (∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))),
              H2Cond P (Z ⟨liftEdge e'.1, hlift_mem e'⟩) X) =
              ∑ e ∈ Eiᶜ, H2Cond P (Z e) X := by
            refine Finset.sum_bij (fun e' _ => ⟨liftEdge e'.1, hlift_mem e'⟩) ?_ ?_ ?_ ?_
            · intro e' _
              rw [Finset.mem_compl]
              intro hmem
              have hi_in : i ∈ liftEdge e'.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).2
              rcases Finset.mem_image.mp hi_in with ⟨k, _, hk⟩
              exact (Finset.mem_erase.mp (emb k).2).1 hk
            · intro e1 _ e2 _ heq
              ext1; exact Finset.image_injective hlift_inj (congrArg Subtype.val heq)
            · intro e he
              have hni : i ∉ e.1 := fun hi_in =>
                (Finset.mem_compl.mp he) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨e.2, hi_in⟩⟩)
              let e' : Finset (Fin (n - 1)) := Finset.univ.filter (fun k => (emb k).1 ∈ e.1)
              have hlift_eq : liftEdge e' = e.1 := by
                ext x
                simp only [liftEdge, Finset.mem_image, e', Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨k, hk, rfl⟩; exact hk
                · intro hx
                  have hxi : x ≠ i := fun h => hni (h ▸ hx)
                  exact ⟨emb.symm ⟨x, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩⟩,
                    by simpa using hx, by simp⟩
              have he'_mem : e' ∈ (Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))) := by
                refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
                have := hlift_card e'
                rw [hlift_eq, (Finset.mem_powersetCard.mp e.2).2] at this
                exact this.symm
              exact ⟨⟨e', he'_mem⟩, Finset.mem_univ _, Subtype.ext hlift_eq⟩
            · intro _ _; rfl
          have h3 : ∑ e ∈ Eiᶜ, H2Cond P (Z e) X = Ztot - pv i := by
            dsimp only [Ztot, pv]
            have := Finset.sum_add_sum_compl Ei (fun e => H2Cond P (Z e) X)
            linarith
          linarith
        rw [hWeq] at hIH
        have hpos_diff : 0 < (aVal (n - 1) S : ℝ) - (bVal n (d'' + 2) S : ℝ) := sub_pos.mpr hlt'
        have hIH2 : H2Cond P (restrictTuple W (Finset.univ.erase i)) X' ≤ cval * (Ztot - pv i) := by
          have hmul : H2Cond P (restrictTuple W (Finset.univ.erase i)) X' ≤
              (((aVal (n - 1) S : ℝ) - (bVal n (d'' + 2) S : ℝ)) / (aVal (n - 1) S : ℝ)) *
                (∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (n - 1)))),
                  H2Cond P (Z' e') X') := by
            rw [div_mul_eq_mul_div, le_div_iff₀ ha'_pos]
            rw [div_mul_eq_mul_div, div_le_iff₀ hpos_diff] at hIH
            linarith
          have hle2 := mul_le_mul_of_nonneg_left hZle hc_nonneg
          linarith
        linarith
      have hbal : ((S : ℝ) + cval * ((n : ℝ) - (S : ℝ))) *
          ((aVal n S : ℝ) / ((aVal n S : ℝ) - (bVal n (d'' + 2) S : ℝ))) =
          (n : ℝ) + ((aVal n S : ℝ) / ((aVal n S : ℝ) - (bVal n (d'' + 2) S : ℝ))) - 1 := by
        have hbin : ((n : ℝ) - 1) * (aVal (n - 1) S : ℝ) = ((n : ℝ) - (S : ℝ)) * (aVal n S : ℝ) := by
          have h1 := aVal_pred_mul hn hS2 hSn
          have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hnS : ((n - S : ℕ) : ℝ) = (n : ℝ) - (S : ℝ) := by rw [Nat.cast_sub hSn]
          rw [hn1, hnS] at h1; exact h1
        exact shearer_balanced (by exact_mod_cast bVal_lt_aVal hn (by omega) hdn hS2 hSn) ha'_pos hbin
      have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
      have hSnR : (S : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
      have hstep := shearer_master_step (W := Wtot) (Z := Ztot) wv pv zv hS_pos hSnR
        hc_nonneg hq_ge hbal hsum_p hsub_w hlocal hres
      exact hstep

/-! ### 3. Reusable Complement-Conditioning Polymatroid & Drop-`i` Determinacy -/

namespace SecAggScheme

variable {K U T : ℕ} {H : Hypergraph K} (S : SecAggScheme H U T)

/-- For any user `i` and coalition `C`, the complement-conditioning function
    `f_i(J) := H_2(X_i | W_i, D_C, Z_{E_{i, C} \ J})` is a polymatroid on `E_{i, C}`. -/
theorem H2Cond_complement_isPolymatroid (C : Finset (Fin K)) (i : Fin K) :
    let Eic := Finset.univ.filter (fun e : {e // e ∈ H.edges} => Disjoint e.1 C ∧ i ∈ e.1)
    let eqv : ↥Eic ≃ Fin Eic.card := Fintype.equivFinOfCardEq (Fintype.card_coe Eic)
    IsPolymatroid Eic.card (fun J =>
      H2Cond S.dist (S.X i) (fun ω =>
        (S.W i ω, S.D C ω,
          restrictTuple (fun (j : Fin Eic.card) ω => S.Z (eqv.symm j).1 ω) Jᶜ ω))) := by
  intro Eic eqv
  let Z' : ∀ j : Fin Eic.card, S.Omega → S.KeyType (eqv.symm j).1 := fun j ω => S.Z (eqv.symm j).1 ω
  refine ⟨?_, ?_, ?_⟩
  · -- f(∅) = 0
    let φ : ((Fin S.L → S.F) ×
        ((∀ _ : ↥C, Fin S.L → S.F) ×
          (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
        (∀ j : ↥((∅ : Finset (Fin Eic.card))ᶜ), S.KeyType (eqv.symm j.1).1)) → S.XType i :=
      fun p => S.enc1 i p.1 fun e =>
        if hd : Disjoint e.1.1 C then
          have he : e.1 ∈ Eic := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, e.2⟩
          (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, he⟩)) ▸
            p.2.2 ⟨eqv ⟨e.1, he⟩, by simp⟩
        else
          p.2.1.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, hd⟩⟩
    have hcomp : S.X i = φ ∘ (fun ω => (S.W i ω, S.D C ω, restrictTuple Z' (∅ : Finset (Fin Eic.card))ᶜ ω)) := by
      funext ω
      dsimp [X, φ, ZUser, D, ZEdges, restrictTuple, Z']
      congr 1; funext e
      by_cases hd : Disjoint e.1.1 C
      · simp only [hd, ↓reduceDIte]
        have he : e.1 ∈ Eic := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, e.2⟩
        exact (eqRec_apply (fun x => S.Z x ω) (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, he⟩))).symm
      · simp [hd]; rfl
    rw [hcomp]; exact H2Cond_zero_of_func S.dist _ φ
  · -- Monotonicity
    intro J1 J2 hsub
    have hcompl : J2ᶜ ⊆ J1ᶜ := Finset.compl_subset_compl.mpr hsub
    let proj : ((Fin S.L → S.F) ×
        ((∀ _ : ↥C, Fin S.L → S.F) ×
          (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
        (∀ j : ↥(J1ᶜ), S.KeyType (eqv.symm j.1).1)) →
        ((Fin S.L → S.F) ×
        ((∀ _ : ↥C, Fin S.L → S.F) ×
          (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
        (∀ j : ↥(J2ᶜ), S.KeyType (eqv.symm j.1).1)) :=
      fun p => (p.1, p.2.1, fun j => p.2.2 ⟨j.1, hcompl j.2⟩)
    exact H2Cond_comp_right_le S.dist (S.X i) _ proj
  · -- Submodularity
    intro J1 J2
    let K1 : Finset (Fin Eic.card) := (J1 ∪ J2)ᶜ
    let A : Finset (Fin Eic.card) := J2 \ J1
    let B : Finset (Fin Eic.card) := J1 \ J2
    let C0 (ω : S.Omega) := (S.W i ω, S.D C ω, restrictTuple Z' K1 ω)
    have hdisj_AB : Disjoint A B :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hJ1c : J1ᶜ = K1 ∪ A := by
      ext x; simp only [K1, A, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hJ2c : J2ᶜ = K1 ∪ B := by
      ext x; simp only [K1, B, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hJ12c : (J1 ∩ J2)ᶜ = K1 ∪ A ∪ B := by
      ext x; simp only [K1, A, B, Finset.mem_compl, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hcond_union : ∀ (U V : Finset (Fin Eic.card)),
        H2Cond S.dist (S.X i) (fun ω => (S.W i ω, S.D C ω, restrictTuple Z' (U ∪ V) ω)) =
        H2Cond S.dist (S.X i) (fun ω => (restrictTuple Z' V ω, (S.W i ω, S.D C ω, restrictTuple Z' U ω))) := by
      intro U V
      apply le_antisymm
      · let proj1 : ((Fin S.L → S.F) ×
            ((∀ _ : ↥C, Fin S.L → S.F) ×
              (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
            (∀ j : ↥(U ∪ V), S.KeyType (eqv.symm j.1).1)) →
            ((∀ j : ↥V, S.KeyType (eqv.symm j.1).1) ×
              ((Fin S.L → S.F) ×
                ((∀ _ : ↥C, Fin S.L → S.F) ×
                  (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
                (∀ j : ↥U, S.KeyType (eqv.symm j.1).1))) := fun p =>
          (fun j => p.2.2 ⟨j.1, Finset.subset_union_right j.2⟩,
           (p.1, p.2.1, fun j => p.2.2 ⟨j.1, Finset.subset_union_left j.2⟩))
        exact H2Cond_comp_right_le S.dist (S.X i) _ proj1
      · let proj2 : ((∀ j : ↥V, S.KeyType (eqv.symm j.1).1) ×
            ((Fin S.L → S.F) ×
              ((∀ _ : ↥C, Fin S.L → S.F) ×
                (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
              (∀ j : ↥U, S.KeyType (eqv.symm j.1).1))) →
            ((Fin S.L → S.F) ×
              ((∀ _ : ↥C, Fin S.L → S.F) ×
                (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
              (∀ j : ↥(U ∪ V), S.KeyType (eqv.symm j.1).1)) := fun p =>
          (p.2.1, p.2.2.1, fun j =>
            if hj : j.1 ∈ U then p.2.2.2 ⟨j.1, hj⟩
            else p.1 ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hj⟩)
        have hcomp : (fun ω => (S.W i ω, S.D C ω, restrictTuple Z' (U ∪ V) ω)) =
            proj2 ∘ (fun ω => (restrictTuple Z' V ω, (S.W i ω, S.D C ω, restrictTuple Z' U ω))) := by
          funext ω; refine Prod.ext rfl (Prod.ext rfl ?_)
          funext j; dsimp [proj2, restrictTuple]; split_ifs <;> rfl
        have := H2Cond_comp_right_le S.dist (S.X i)
          (fun ω => (restrictTuple Z' V ω, (S.W i ω, S.D C ω, restrictTuple Z' U ω))) proj2
        rwa [← hcomp] at this
    dsimp only
    rw [hJ1c, hJ2c, hJ12c, hcond_union K1 A, hcond_union K1 B, hcond_union (K1 ∪ A) B]
    have hAB : H2Cond S.dist (S.X i) (fun ω => (restrictTuple Z' B ω, (S.W i ω, S.D C ω, restrictTuple Z' (K1 ∪ A) ω))) =
        H2Cond S.dist (S.X i) (fun ω => (restrictTuple Z' B ω, (restrictTuple Z' A ω, C0 ω))) := by
      apply le_antisymm
      · let p1 : ((∀ j : ↥B, S.KeyType (eqv.symm j.1).1) ×
            ((Fin S.L → S.F) ×
              ((∀ _ : ↥C, Fin S.L → S.F) ×
                (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
              (∀ j : ↥(K1 ∪ A), S.KeyType (eqv.symm j.1).1))) →
            ((∀ j : ↥B, S.KeyType (eqv.symm j.1).1) ×
              ((∀ j : ↥A, S.KeyType (eqv.symm j.1).1) ×
                ((Fin S.L → S.F) ×
                  ((∀ _ : ↥C, Fin S.L → S.F) ×
                    (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
                  (∀ j : ↥K1, S.KeyType (eqv.symm j.1).1)))) := fun p =>
          (p.1, (fun j => p.2.2.2 ⟨j.1, Finset.subset_union_right j.2⟩,
                 (p.2.1, p.2.2.1, fun j => p.2.2.2 ⟨j.1, Finset.subset_union_left j.2⟩)))
        exact H2Cond_comp_right_le S.dist (S.X i)
          (fun ω => (restrictTuple Z' B ω, (S.W i ω, S.D C ω, restrictTuple Z' (K1 ∪ A) ω))) p1
      · let p2 : ((∀ j : ↥B, S.KeyType (eqv.symm j.1).1) ×
            ((∀ j : ↥A, S.KeyType (eqv.symm j.1).1) ×
              ((Fin S.L → S.F) ×
                ((∀ _ : ↥C, Fin S.L → S.F) ×
                  (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
                (∀ j : ↥K1, S.KeyType (eqv.symm j.1).1)))) →
            ((∀ j : ↥B, S.KeyType (eqv.symm j.1).1) ×
              ((Fin S.L → S.F) ×
                ((∀ _ : ↥C, Fin S.L → S.F) ×
                  (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
                (∀ j : ↥(K1 ∪ A), S.KeyType (eqv.symm j.1).1))) := fun p =>
          (p.1, (p.2.2.1, p.2.2.2.1, fun j =>
            if hj : j.1 ∈ K1 then p.2.2.2.2 ⟨j.1, hj⟩
            else p.2.1 ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hj⟩))
        have hcomp : (fun ω => (restrictTuple Z' B ω, (S.W i ω, S.D C ω, restrictTuple Z' (K1 ∪ A) ω))) =
            p2 ∘ (fun ω => (restrictTuple Z' B ω, (restrictTuple Z' A ω, C0 ω))) := by
          funext ω; refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          funext j; dsimp [p2, restrictTuple, C0]; split_ifs <;> rfl
        have := H2Cond_comp_right_le S.dist (S.X i)
          (fun ω => (restrictTuple Z' B ω, (restrictTuple Z' A ω, C0 ω))) p2
        rwa [← hcomp] at this
    rw [hAB]
    have hZAB : I2Cond S.dist (restrictTuple Z' B) (restrictTuple Z' A) C0 = 0 := by
      let c0Idx : Finset (PrimIdx H) :=
        insert (Sum.inl i) (DIdx H C ∪ K1.image (fun j => Sum.inr (eqv.symm j).1))
      let aIdx : Finset (PrimIdx H) := A.image (fun j => Sum.inr (eqv.symm j).1)
      let bIdx : Finset (PrimIdx H) := B.image (fun j => Sum.inr (eqv.symm j).1)
      have hsep : bIdx ∩ aIdx ⊆ c0Idx := by
        intro idx hidx
        rcases Finset.mem_inter.mp hidx with ⟨hb, ha⟩
        rcases Finset.mem_image.mp hb with ⟨j1, hj1, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨j2, hj2, heq⟩
        have hj12 : j1 = j2 := eqv.symm.injective (Subtype.ext (Sum.inr.inj heq).symm)
        subst hj12
        exact absurd hj2 (Finset.disjoint_left.mp hdisj_AB.symm hj1)
      let fB : (∀ idx : ↥bIdx, S.PrimCoord idx.1) → (∀ j : ↥B, S.KeyType (eqv.symm j.1).1) :=
        fun p j => p ⟨Sum.inr (eqv.symm j.1).1, Finset.mem_image_of_mem _ j.2⟩
      let fA : (∀ idx : ↥aIdx, S.PrimCoord idx.1) → (∀ j : ↥A, S.KeyType (eqv.symm j.1).1) :=
        fun p j => p ⟨Sum.inr (eqv.symm j.1).1, Finset.mem_image_of_mem _ j.2⟩
      have h0 := I2Cond_piDist_eq_zero S.primDist bIdx aIdx c0Idx hsep fB fA
      rw [← dist_eq_piDist] at h0
      let toC0 : (∀ idx : ↥c0Idx, S.PrimCoord idx.1) →
          ((Fin S.L → S.F) ×
            ((∀ _ : ↥C, Fin S.L → S.F) ×
              (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
            (∀ j : ↥K1, S.KeyType (eqv.symm j.1).1)) :=
        fun p =>
          (p ⟨Sum.inl i, Finset.mem_insert_self _ _⟩,
           (fun k => p ⟨Sum.inl k.1, Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2)))⟩,
            fun e => p ⟨Sum.inr e.1, Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩))))⟩),
           fun j => p ⟨Sum.inr (eqv.symm j.1).1, Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2))⟩)
      have hheK1 : ∀ (e : ↥H.edges), Sum.inr e ∈ c0Idx → Disjoint e.1 C →
          ∃ j ∈ K1, (eqv.symm j).1 = e := by
        intro e hmem hd
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · cases h1
        · rcases Finset.mem_union.mp h2 with h3 | h4
          · rcases Finset.mem_union.mp h3 with h5 | h6
            · rcases Finset.mem_image.mp h5 with ⟨_, _, heq⟩; cases heq
            · rcases Finset.mem_image.mp h6 with ⟨e', he', heq⟩
              cases heq; exact absurd hd (Finset.mem_filter.mp he').2
          · rcases Finset.mem_image.mp h4 with ⟨j, hj, heq⟩
            exact ⟨j, hj, Sum.inr.inj heq⟩
      let fromC0 : ((Fin S.L → S.F) ×
          ((∀ _ : ↥C, Fin S.L → S.F) ×
            (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
          (∀ j : ↥K1, S.KeyType (eqv.symm j.1).1)) → (∀ idx : ↥c0Idx, S.PrimCoord idx.1) :=
        fun p idx => by
          cases h : idx.1 with
          | inl k =>
            by_cases hki : k = i
            · exact hki.symm ▸ p.1
            · have hkC : k ∈ C := by
                have hmem := idx.2; rw [h] at hmem
                rcases Finset.mem_insert.mp hmem with h1 | h2
                · exact absurd (Sum.inl.inj h1) hki
                · rcases Finset.mem_union.mp h2 with h3 | h4
                  · rcases Finset.mem_union.mp h3 with h5 | h6
                    · rcases Finset.mem_image.mp h5 with ⟨k', hk', heq⟩; cases heq; exact hk'
                    · rcases Finset.mem_image.mp h6 with ⟨_, _, heq⟩; cases heq
                  · rcases Finset.mem_image.mp h4 with ⟨_, _, heq⟩; cases heq
              exact p.2.1.1 ⟨k, hkC⟩
          | inr e =>
            by_cases hd : Disjoint e.1 C
            · have heK1 := hheK1 e (h ▸ idx.2) hd
              exact heK1.choose_spec.2 ▸ p.2.2 ⟨heK1.choose, heK1.choose_spec.1⟩
            · exact p.2.1.2 ⟨e, Finset.mem_filter.mpr ⟨e.2, hd⟩⟩
      have h1 : C0 = toC0 ∘ restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx := rfl
      have h2 : restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx = fromC0 ∘ C0 := by
        funext ω idx
        cases idx with | mk v hv =>
        cases v with
        | inl k =>
          dsimp [fromC0, C0, restrictTuple]
          by_cases hki : k = i
          · subst hki; simp; rfl
          · simp [hki]; rfl
        | inr e =>
          dsimp [fromC0, C0, restrictTuple]
          by_cases hd : Disjoint e.1 C
          · simp only [hd, ↓reduceDIte]
            exact (eqRec_apply (fun x => S.Z x ω) (hheK1 e hv hd).choose_spec.2).symm
          · simp [hd]; rfl
      have hC0_eq1 : H2 S.dist C0 = H2 S.dist (restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx) :=
        le_antisymm (by rw [h1]; exact H2_comp_le S.dist _ toC0)
          (by rw [h2]; exact H2_comp_le S.dist _ fromC0)
      have hC0_eq2 : ∀ {β : Type} [Fintype β] (f : S.Omega → β),
          H2 S.dist (fun ω => (f ω, C0 ω)) =
          H2 S.dist (fun ω => (f ω, restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx ω)) := by
        intro β _ f
        apply le_antisymm
        · have hf1 : (fun ω => (f ω, C0 ω)) = (fun p => (p.1, toC0 p.2)) ∘
              (fun ω => (f ω, restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx ω)) := by
            funext ω; simp [h1]
          rw [hf1]; exact H2_comp_le S.dist _ _
        · have hf2 : (fun ω => (f ω, restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx ω)) =
              (fun p => (p.1, fromC0 p.2)) ∘ (fun ω => (f ω, C0 ω)) := by
            funext ω; simp [h2]
          rw [hf2]; exact H2_comp_le S.dist _ _
      unfold I2Cond at h0 ⊢
      have ha := hC0_eq2 (restrictTuple Z' B)
      have hb := hC0_eq2 (restrictTuple Z' A)
      have hab := hC0_eq2 (fun ω => (restrictTuple Z' B ω, restrictTuple Z' A ω))
      have hassoc1 : H2 S.dist (fun ω => (restrictTuple Z' B ω, restrictTuple Z' A ω, C0 ω)) =
          H2 S.dist (fun ω => ((restrictTuple Z' B ω, restrictTuple Z' A ω), C0 ω)) :=
        (H2_pair_assoc S.dist _ _ _).symm
      have hassoc2 : H2 S.dist (fun ω => (restrictTuple Z' B ω, restrictTuple Z' A ω,
          restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx ω)) =
          H2 S.dist (fun ω => ((restrictTuple Z' B ω, restrictTuple Z' A ω),
          restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx ω)) :=
        (H2_pair_assoc S.dist _ _ _).symm
      change H2 S.dist (fun ω => (restrictTuple Z' B ω, restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx ω)) +
        H2 S.dist (fun ω => (restrictTuple Z' A ω, restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx ω)) -
        H2 S.dist (fun ω => (restrictTuple Z' B ω, restrictTuple Z' A ω,
          restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx ω)) -
        H2 S.dist (restrictTuple (fun idx (ω : S.Omega) => ω idx) c0Idx) = 0 at h0
      linarith
    have hnonneg := I2Cond_nonneg S.dist (restrictTuple Z' B) (restrictTuple Z' A) (fun ω => (S.X i ω, C0 ω))
    have h1 : I2Cond S.dist (S.X i) (restrictTuple Z' B) C0 =
        I2Cond S.dist (restrictTuple Z' B) (S.X i) C0 := I2Cond_comm _ _ _ _
    have h2 : I2Cond S.dist (S.X i) (restrictTuple Z' B) (fun ω => (restrictTuple Z' A ω, C0 ω)) =
        I2Cond S.dist (restrictTuple Z' B) (S.X i) (fun ω => (restrictTuple Z' A ω, C0 ω)) := I2Cond_comm _ _ _ _
    rw [I2Cond_eq_sub] at hZAB hnonneg
    rw [I2Cond_eq_sub, I2Cond_eq_sub] at h1 h2
    have hreord1 : H2Cond S.dist (restrictTuple Z' B) (fun ω => (S.X i ω, (restrictTuple Z' A ω, C0 ω))) =
        H2Cond S.dist (restrictTuple Z' B) (fun ω => (restrictTuple Z' A ω, (S.X i ω, C0 ω))) :=
      H2Cond_reord_3b S.dist (restrictTuple Z' B) (S.X i) (restrictTuple Z' A) C0
    change H2Cond S.dist (S.X i) C0 +
        H2Cond S.dist (S.X i) (fun ω => (restrictTuple Z' B ω, (restrictTuple Z' A ω, C0 ω))) ≤
        H2Cond S.dist (S.X i) (fun ω => (restrictTuple Z' A ω, C0 ω)) +
        H2Cond S.dist (S.X i) (fun ω => (restrictTuple Z' B ω, C0 ω))
    linarith

/-- Drop-`i` determinacy on any hypergraph `H`: if `B ⊆ H_C \ {i}` has size `U - T`,
    then `H_q(W_i | X_i, D_C, Z_{M_{i, B}}) = 0` where `M_{i, B} = {e ∈ E_{i, C} | e ∩ B ≠ ∅}`. -/
lemma drop_i_determinacy (hdec : S.IsDecodable) (C : Finset (Fin K)) (hC : C.card = T)
    (i : Fin K) (hi : i ∉ C) (B : Finset (Fin K))
    (hB_sub : B ⊆ (Hypergraph.honestUsers C).erase i) (hB_card : B.card = U - T) (hTU : T < U) :
    HqCond S.q S.dist (S.W i)
      (fun ω => (S.X i ω, S.D C ω,
        restrictTuple (fun e ω => S.Z e ω)
          ((Finset.univ : Finset ↥H.edges).filter (fun e =>
            Disjoint e.1 C ∧ i ∈ e.1 ∧ ¬ Disjoint e.1 B)) ω)) = 0 := by
  have hqpos : 0 < log2 S.q := log2_pos_of_two_le S.two_le_q
  have hBC : Disjoint B C := Disjoint.mono_left (hB_sub.trans (Finset.erase_subset _ _)) disjoint_sdiff_self_left
  have hi_not_B : i ∉ B := fun h => (Finset.mem_erase.mp (hB_sub h)).1 rfl
  let U2 := C ∪ B
  let U1 := insert i U2
  have hU2_card : U2.card = U := by
    rw [Finset.card_union_of_disjoint hBC.symm, hC, hB_card]; omega
  have hi_not_U2 : i ∉ U2 := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact hi h1
    · exact hi_not_B h2
  have hU1_card : U ≤ U1.card := by
    rw [Finset.card_insert_of_notMem hi_not_U2, hU2_card]; omega
  have hdec0 := hdec U1 U2 hU1_card (Finset.subset_insert i U2) (by omega)
  unfold HqCond at hdec0
  have hdec2 : H2Cond S.dist (S.Sigma U1)
      (fun ω => (S.XSet U1 ω, S.YSet U1 U2 hU1_card (Finset.subset_insert i U2) ω)) = 0 :=
    (div_eq_zero_iff.mp hdec0).resolve_right (ne_of_gt hqpos)
  let M := (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ ¬ Disjoint e.1 B)
  let mIdx : Finset (PrimIdx H) := M.image Sum.inr
  let s3Idx : Finset (PrimIdx H) := DIdx H C ∪ mIdx
  let s1Idx : Finset (PrimIdx H) :=
    insert (Sum.inl i) ((Finset.univ.filter (fun e : {e // e ∈ H.edges} => i ∈ e.1)).image Sum.inr)
  let s2Idx : Finset (PrimIdx H) :=
    B.image Sum.inl ∪ (Finset.univ.filter (fun e : {e // e ∈ H.edges} => i ∉ e.1)).image Sum.inr
  have hsep : s1Idx ∩ s2Idx ⊆ s3Idx := by
    intro idx hidx
    rcases Finset.mem_inter.mp hidx with ⟨h1, h2⟩
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_union.mp h2 with h2a | h2b
      · rcases Finset.mem_image.mp h2a with ⟨k, hk, heq⟩
        cases heq; exact absurd hk hi_not_B
      · rcases Finset.mem_image.mp h2b with ⟨_, _, heq⟩; cases heq
    · rcases Finset.mem_image.mp h1' with ⟨e, he, rfl⟩
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · rcases Finset.mem_image.mp h2a with ⟨_, _, heq⟩; cases heq
      · rcases Finset.mem_image.mp h2b with ⟨e', he', heq⟩
        cases heq
        exact absurd (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').2
  let rest (ω : S.Omega) := restrictTuple (fun idx (ω : S.Omega) => ω idx) s2Idx ω
  let s3Var (ω : S.Omega) := restrictTuple (fun idx (ω : S.Omega) => ω idx) s3Idx ω
  have hdet_full : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, s3Var ω, rest ω)) = 0 := by
    let getW : (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1) ×
        (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) → (k : Fin K) → k ∈ U2 → (Fin S.L → S.F) :=
      fun p k hk =>
        if hkC : k ∈ C then
          p.2.1 ⟨Sum.inl k, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkC))⟩
        else
          p.2.2 ⟨Sum.inl k, Finset.mem_union_left _
            (Finset.mem_image_of_mem _ ((Finset.mem_union.mp hk).resolve_left hkC))⟩
    let getZ : (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1) ×
        (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) → (e : {e // e ∈ H.edges}) → ¬ Disjoint e.1 U2 → S.KeyType e :=
      fun p e hnd =>
        if hdC : Disjoint e.1 C then
          if hi_e : i ∈ e.1 then
            have hndB : ¬ Disjoint e.1 B := by
              intro hdB; exact hnd (Finset.disjoint_union_right.mpr ⟨hdC, hdB⟩)
            p.2.1 ⟨Sum.inr e, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, hi_e, hndB⟩))⟩
          else
            p.2.2 ⟨Sum.inr e, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_e⟩))⟩
        else
          p.2.1 ⟨Sum.inr e, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC⟩)))⟩
    let toObs : (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1) ×
        (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) →
        ((∀ k : ↥U1, S.XType k.1) × (∀ k : ↥U2, S.YType U1 hU1_card k.1)) :=
      fun p =>
        (fun k =>
          if hki : k.1 = i then hki.symm ▸ p.1
          else
            have hkU2 : k.1 ∈ U2 := (Finset.mem_insert.mp k.2).resolve_left hki
            S.enc1 k.1 (getW p k.1 hkU2) (fun e => getZ p e.1 (by
              rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, hkU2⟩)),
         fun k =>
           S.enc2 U1 hU1_card k.1 (Finset.mem_insert_of_mem k.2) (getW p k.1 k.2) (fun e => getZ p e.1 (by
             rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, k.2⟩)))
    have htoObs : (fun ω => (S.XSet U1 ω, S.YSet U1 U2 hU1_card (Finset.subset_insert i U2) ω)) =
        toObs ∘ (fun ω => (S.X i ω, s3Var ω, rest ω)) := by
      funext ω
      have hgW : ∀ k hk, getW (S.X i ω, s3Var ω, rest ω) k hk = S.W k ω := by
        intro k hk; dsimp [getW, s3Var, rest, restrictTuple, W]; by_cases hkC : k ∈ C <;> simp [hkC] <;> rfl
      have hgZ : ∀ e hnd, getZ (S.X i ω, s3Var ω, rest ω) e hnd = S.Z e ω := by
        intro e hnd; dsimp [getZ, s3Var, rest, restrictTuple, Z]
        by_cases hdC : Disjoint e.1 C
        · by_cases hi_e : i ∈ e.1 <;> simp [hdC, hi_e] <;> rfl
        · simp [hdC]; rfl
      ext k
      · dsimp [XSet, toObs]
        split_ifs with hki
        · cases k with | mk v hv => dsimp at hki; subst hki; rfl
        · dsimp [X, ZUser]; rw [hgW k.1 ((Finset.mem_insert.mp k.2).resolve_left hki)]; congr 1; funext e
          exact (hgZ e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, (Finset.mem_insert.mp k.2).resolve_left hki⟩)).symm
      · dsimp [YSet, Y, toObs, ZUser]; rw [hgW k.1 k.2]; congr 1; funext e
        exact (hgZ e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, k.2⟩)).symm
    have hSig0 : H2Cond S.dist (S.Sigma U1) (fun ω => (S.X i ω, s3Var ω, rest ω)) = 0 := by
      have hle := H2Cond_comp_right_le S.dist (S.Sigma U1) (fun ω => (S.X i ω, s3Var ω, rest ω)) toObs
      have hge := H2Cond_nonneg S.dist (S.Sigma U1) (fun ω => (S.X i ω, s3Var ω, rest ω))
      rw [← htoObs] at hle; linarith
    let recW : (Fin S.L → S.F) × (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1) ×
        (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) → (Fin S.L → S.F) :=
      fun p l => p.1 l - ∑ k ∈ U2.attach, getW p.2 k.1 k.2 l
    have hrecW : S.W i = recW ∘ (fun ω => (S.Sigma U1 ω, (S.X i ω, s3Var ω, rest ω))) := by
      funext ω l
      have hgW : ∀ k hk, getW (S.X i ω, s3Var ω, rest ω) k hk = S.W k ω := by
        intro k hk; dsimp [getW, s3Var, rest, restrictTuple, W]; by_cases hkC : k ∈ C <;> simp [hkC] <;> rfl
      change S.W i ω l = (∑ k ∈ U1, S.W k ω l) - ∑ k ∈ U2.attach, getW (S.X i ω, s3Var ω, rest ω) k.1 k.2 l
      have hsum : (∑ k ∈ U2.attach, getW (S.X i ω, s3Var ω, rest ω) k.1 k.2 l) = ∑ k ∈ U2, S.W k ω l := by
        rw [← Finset.sum_attach U2 (fun k => S.W k ω l)]
        exact Finset.sum_congr rfl fun k _ => congrFun (hgW k.1 k.2) l
      rw [hsum, Finset.sum_insert hi_not_U2]; ring
    have hle := H2Cond_le_of_zero_pair S.dist (S.W i) (S.Sigma U1)
      (fun ω => (S.X i ω, s3Var ω, rest ω)) (by rw [hrecW]; exact H2Cond_zero_of_func S.dist _ _)
    have hge := H2Cond_nonneg S.dist (S.W i) (fun ω => (S.X i ω, s3Var ω, rest ω))
    linarith
  let fWX : (∀ idx : ↥s1Idx, S.PrimCoord idx.1) → (Fin S.L → S.F) × S.XType i :=
    fun p =>
      let wi : Fin S.L → S.F := p ⟨Sum.inl i, Finset.mem_insert_self _ _⟩
      let zi : ∀ e : {e : {e // e ∈ H.edges} // i ∈ e.1}, S.KeyType e.1 :=
        fun e => p ⟨Sum.inr e.1, Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩))⟩
      (wi, S.enc1 i wi zi)
  have hind := I2Cond_piDist_eq_zero S.primDist s1Idx s2Idx s3Idx hsep fWX id
  rw [← dist_eq_piDist] at hind
  change I2Cond S.dist (fun ω => (S.W i ω, S.X i ω)) rest s3Var = 0 at hind
  have hI_W : I2Cond S.dist (S.W i) rest (fun ω => (S.X i ω, s3Var ω)) = 0 := by
    have hge := I2Cond_nonneg S.dist (S.W i) rest (fun ω => (S.X i ω, s3Var ω))
    have hge2 := I2Cond_nonneg S.dist (S.X i) rest s3Var
    have hchain : I2Cond S.dist (fun ω => (S.W i ω, S.X i ω)) rest s3Var =
        I2Cond S.dist (S.X i) rest s3Var + I2Cond S.dist (S.W i) rest (fun ω => (S.X i ω, s3Var ω)) := by
      rw [I2Cond_eq_sub, I2Cond_eq_sub, I2Cond_eq_sub, H2Cond_pair_left, H2Cond_pair_left]
      have hreord : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, (rest ω, s3Var ω))) =
          H2Cond S.dist (S.W i) (fun ω => (rest ω, (S.X i ω, s3Var ω))) :=
        H2Cond_reord_3b S.dist (S.W i) (S.X i) rest s3Var
      linarith
    linarith
  rw [I2Cond_eq_sub] at hI_W
  have hreord2 : H2Cond S.dist (S.W i) (fun ω => (rest ω, (S.X i ω, s3Var ω))) =
      H2Cond S.dist (S.W i) (fun ω => (S.X i ω, s3Var ω, rest ω)) :=
    H2Cond_reord_3c S.dist (S.W i) rest (S.X i) s3Var
  have h0_s3 : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, s3Var ω)) = 0 := by linarith
  let toS3 : (S.XType i ×
      ((∀ _ : ↥C, Fin S.L → S.F) ×
        (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
      (∀ e : ↥M, S.KeyType e.1)) → (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1)) :=
    fun p => (p.1, fun idx => by
      cases h : idx.1 with
      | inl k =>
        have hkC : k ∈ C := by
          have hmem := idx.2; rw [h] at hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_union.mp h1 with h3 | h4
            · rcases Finset.mem_image.mp h3 with ⟨k', hk', heq⟩; cases heq; exact hk'
            · rcases Finset.mem_image.mp h4 with ⟨_, _, heq⟩; cases heq
          · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
        exact p.2.1.1 ⟨k, hkC⟩
      | inr e =>
        by_cases hd : Disjoint e.1 C
        · have heM : e ∈ M := by
            have hmem := idx.2; rw [h] at hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · rcases Finset.mem_union.mp h1 with h3 | h4
              · rcases Finset.mem_image.mp h3 with ⟨_, _, heq⟩; cases heq
              · rcases Finset.mem_image.mp h4 with ⟨e', he', heq⟩
                cases heq; exact absurd hd (Finset.mem_filter.mp he').2
            · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩; cases heq; exact he'
          exact p.2.2 ⟨e, heM⟩
        · exact p.2.1.2 ⟨e, Finset.mem_filter.mpr ⟨e.2, hd⟩⟩)
  have htoS3 : (fun ω => (S.X i ω, s3Var ω)) =
      toS3 ∘ (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) M ω)) := by
    funext ω; ext idx
    · rfl
    · cases idx with | mk v hv =>
      cases v with
      | inl k => rfl
      | inr e => dsimp [toS3, s3Var, restrictTuple, D, ZEdges, Z]; by_cases hd : Disjoint e.1 C <;> simp [hd] <;> rfl
  have hle := H2Cond_comp_right_le S.dist (S.W i)
    (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) M ω)) toS3
  have hge := H2Cond_nonneg S.dist (S.W i)
    (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) M ω))
  rw [← htoS3] at hle
  unfold HqCond
  have hzero : H2Cond S.dist (S.W i)
      (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) M ω)) = 0 := by linarith
  rw [hzero, zero_div]

end SecAggScheme

/-! ### 4. Theorem 2 Part 2: Symmetric Key-Rate and Round-1 Converses -/

set_option maxHeartbeats 800000 in
/-- Per-coalition key-rate converse on `K_K^{(S)}`. -/
lemma thm_shearer_coalition_key_converse {K U T S : ℕ} (hS2 : 2 ≤ S) (hTU : T < U) (hUK : U < K)
    (hSKT : S ≤ K - T)
    (sch : SecAggScheme (Hypergraph.completeUniform K S (by omega)) U T)
    (hvalid : sch.IsValid) (C : Finset (Fin K)) (hC : C.card = T) :
    let a : ℝ := (aVal (K - T) S : ℝ)
    let b : ℝ := (bVal (K - T) (U - T) S : ℝ)
    (Nat.choose (K - T) S : ℝ) * ((S : ℝ) / (a - b)) ≤
      (∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
        (fun e => Disjoint e.1 C), Hq sch.q sch.dist (sch.Z e)) / (sch.L : ℝ) := by
  intro a b
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hLpos : (0 : ℝ) < (sch.L : ℝ) := Nat.cast_pos.mpr sch.hL
  have hn2 : 2 ≤ K - T := by omega
  have hd1 : 1 ≤ U - T := by omega
  have hdn : U - T ≤ (K - T) - 1 := by omega
  let HC := Hypergraph.honestUsers C
  have hHC_card : Fintype.card ↥HC = K - T := by
    rw [Fintype.card_coe]; simp [HC, Hypergraph.honestUsers, Finset.card_sdiff, hC]
  let emb : Fin (K - T) ≃ ↥HC := (Fintype.equivFinOfCardEq hHC_card).symm
  let liftE : Finset (Fin (K - T)) → Finset (Fin K) := fun e => e.image (fun j => (emb j).1)
  have hlift_inj : Function.Injective (fun j : Fin (K - T) => (emb j).1) :=
    Subtype.val_injective.comp emb.injective
  have hlift_mem : ∀ e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))),
      liftE e.1 ∈ (Hypergraph.completeUniform K S (by omega)).edges := fun e =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ hlift_inj, (Finset.mem_powersetCard.mp e.2).2]⟩
  let W' : ∀ j : Fin (K - T), sch.Omega → (Fin sch.L → sch.F) := fun j => sch.W (emb j).1
  let Z' : ∀ e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))),
      sch.Omega → sch.KeyType ⟨liftE e.1, hlift_mem e⟩ := fun e => sch.Z ⟨liftE e.1, hlift_mem e⟩
  let X' (ω : sch.Omega) := (sch.XAll ω, sch.D C ω)
  have hdec' : ∀ (j : Fin (K - T)) (B' : Finset (Fin (K - T))),
      B' ∈ (Finset.univ.erase j).powersetCard (U - T) →
      H2Cond sch.dist (W' j) (fun ω => (X' ω,
        restrictTuple Z' (Finset.univ.filter (fun e => e.1 ∈ meetEdges (K - T) S j B')) ω)) = 0 := by
    intro j B' hB'
    have hji : (emb j).1 ∉ C := (Finset.mem_sdiff.mp (emb j).2).2
    let B : Finset (Fin K) := liftE B'
    have hB_sub : B ⊆ HC.erase (emb j).1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, (emb k).2⟩
      have hkj : k = j := hlift_inj heq
      subst hkj
      exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB').1 hk)).1 rfl
    have hB_card : B.card = U - T := by
      rw [Finset.card_image_of_injective _ hlift_inj, (Finset.mem_powersetCard.mp hB').2]
    have h0 := sch.drop_i_determinacy hvalid.1 C hC (emb j).1 hji B hB_sub hB_card hTU
    unfold HqCond at h0
    let Mtarget := (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
      (fun e => Disjoint e.1 C ∧ (emb j).1 ∈ e.1 ∧ ¬ Disjoint e.1 B)
    have h0' : H2Cond sch.dist (sch.W (emb j).1) (fun ω => (sch.X (emb j).1 ω, sch.D C ω,
        restrictTuple (fun e ω => sch.Z e ω) Mtarget ω)) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hqpos)
    let Msrc := Finset.univ.filter (fun e : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))) =>
      e.1 ∈ meetEdges (K - T) S j B')
    let proj : (((∀ k : Fin K, sch.XType k) ×
        ((∀ _ : ↥C, Fin sch.L → sch.F) ×
          (∀ e : {e : {e // e ∈ (Hypergraph.completeUniform K S (by omega)).edges} //
            e.1 ∈ (Hypergraph.completeUniform K S (by omega)).colludingEdges C}, sch.KeyType e.1))) ×
        (∀ e' : ↥Msrc, sch.KeyType ⟨liftE e'.1.1, hlift_mem e'.1⟩)) →
        (sch.XType (emb j).1 ×
          ((∀ _ : ↥C, Fin sch.L → sch.F) ×
            (∀ e : {e : {e // e ∈ (Hypergraph.completeUniform K S (by omega)).edges} //
              e.1 ∈ (Hypergraph.completeUniform K S (by omega)).colludingEdges C}, sch.KeyType e.1)) ×
          (∀ e : ↥Mtarget, sch.KeyType e.1)) := fun p =>
      (p.1.1 (emb j).1, p.1.2, fun e =>
        let e' : Finset (Fin (K - T)) := Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1)
        have hdisjC : Disjoint e.1.1 C := (Finset.mem_filter.mp e.2).2.1
        have hlift_eq : liftE e' = e.1.1 := by
          ext x
          simp only [liftE, Finset.mem_image, e', Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro hx
            have hxHC : x ∈ HC := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisjC hx⟩
            exact ⟨emb.symm ⟨x, hxHC⟩, by simpa using hx, by simp⟩
        have he'_mem : e' ∈ (Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))) := by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          have h1 := Finset.card_image_of_injective e' hlift_inj
          change (liftE e').card = e'.card at h1
          rw [hlift_eq, (Finset.mem_powersetCard.mp e.1.2).2] at h1
          exact h1.symm
        have he'_meet : (⟨e', he'_mem⟩ : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (K - T))))) ∈ Msrc := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨he'_mem,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2.2.1⟩⟩
          · rw [Finset.not_disjoint_iff]
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp e.2).2.2.2 with ⟨x, hxe, hxB⟩
            rcases Finset.mem_image.mp hxB with ⟨k, hkB', rfl⟩
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩, hkB'⟩
        have heq : (⟨liftE e', hlift_mem ⟨e', he'_mem⟩⟩ :
            {e // e ∈ (Hypergraph.completeUniform K S (by omega)).edges}) = e.1 := Subtype.ext hlift_eq
        heq ▸ p.2 ⟨⟨e', he'_mem⟩, he'_meet⟩)
    have hcomp : (fun ω => (sch.X (emb j).1 ω, sch.D C ω,
        restrictTuple (fun e ω => sch.Z e ω) Mtarget ω)) =
        proj ∘ (fun ω => (X' ω, restrictTuple Z' Msrc ω)) := by
      funext ω; refine Prod.ext rfl (Prod.ext rfl ?_); funext e
      dsimp [proj, restrictTuple, Z']
      have hdisjC : Disjoint e.1.1 C := (Finset.mem_filter.mp e.2).2.1
      have hlift_eq : liftE (Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1)) = e.1.1 := by
        ext x
        simp only [liftE, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx
          have hxHC : x ∈ HC := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisjC hx⟩
          exact ⟨emb.symm ⟨x, hxHC⟩, by simpa using hx, by simp⟩
      have he'_mem : Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1) ∈
          (Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))) := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        have h1 := Finset.card_image_of_injective (Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1)) hlift_inj
        change (liftE _).card = _ at h1
        rw [hlift_eq, (Finset.mem_powersetCard.mp e.1.2).2] at h1
        exact h1.symm
      have heq : (⟨liftE (Finset.univ.filter (fun k => (emb k).1 ∈ e.1.1)), hlift_mem ⟨_, he'_mem⟩⟩ :
          {e // e ∈ (Hypergraph.completeUniform K S (by omega)).edges}) = e.1 := Subtype.ext hlift_eq
      exact (eqRec_apply (fun x => sch.Z x ω) heq).symm
    have hle := H2Cond_comp_right_le sch.dist (W' j) (fun ω => (X' ω, restrictTuple Z' Msrc ω)) proj
    have hge := H2Cond_nonneg sch.dist (W' j) (fun ω => (X' ω, restrictTuple Z' Msrc ω))
    rw [← hcomp] at hle
    have h0'' : H2Cond sch.dist (W' j) (fun ω => (sch.X (emb j).1 ω, sch.D C ω,
        restrictTuple (fun e ω => sch.Z e ω) Mtarget ω)) = 0 := h0'
    exact le_antisymm (by linarith) hge
  have hM := thm_shearer_master_inequality (U - T) hd1 (K - T) S sch.dist W' Z' X' hn2 hdn hS2 hSKT hdec'
  have hpriv := (sch.lem_prelim_round1_privacy hvalid hTU hUK C (le_of_eq hC)).2
  rw [hC] at hpriv
  unfold HqCond at hpriv
  have hpriv2 : H2Cond sch.dist (sch.WSet HC) X' = ((K - T : ℕ) : ℝ) * (sch.L : ℝ) * log2 sch.q := by
    have := (div_eq_iff (ne_of_gt hqpos)).mp hpriv; linarith
  have hWeq : H2Cond sch.dist (restrictTuple W' Finset.univ) X' = H2Cond sch.dist (sch.WSet HC) X' := by
    let φ₁ : (∀ _ : ↥HC, Fin sch.L → sch.F) → (∀ _ : ↥(Finset.univ : Finset (Fin (K - T))), Fin sch.L → sch.F) :=
      fun g j => g (emb j.1)
    let φ₂ : (∀ _ : ↥(Finset.univ : Finset (Fin (K - T))), Fin sch.L → sch.F) → (∀ _ : ↥HC, Fin sch.L → sch.F) :=
      fun f k => f ⟨emb.symm k, Finset.mem_univ _⟩
    apply le_antisymm
    · have hc : restrictTuple W' Finset.univ = φ₁ ∘ sch.WSet HC := rfl
      rw [hc]; exact H2Cond_comp_left_le sch.dist (sch.WSet HC) φ₁ X'
    · have hc : sch.WSet HC = φ₂ ∘ restrictTuple W' Finset.univ := by
        funext ω k; dsimp [φ₂, SecAggScheme.WSet, restrictTuple, W']; simp
      rw [hc]; exact H2Cond_comp_left_le sch.dist (restrictTuple W' Finset.univ) φ₂ X'
  have hZle : (∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))),
      H2Cond sch.dist (Z' e') X') ≤
      ∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
        (fun e => Disjoint e.1 C), H2 sch.dist (sch.Z e) := by
    have h1 : (∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))),
        H2Cond sch.dist (Z' e') X') ≤
        ∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))),
          H2 sch.dist (sch.Z ⟨liftE e'.1, hlift_mem e'⟩) :=
      Finset.sum_le_sum fun e' _ => H2Cond_le sch.dist (Z' e') X'
    have h2 : (∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))),
        H2 sch.dist (sch.Z ⟨liftE e'.1, hlift_mem e'⟩)) =
        ∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
          (fun e => Disjoint e.1 C), H2 sch.dist (sch.Z e) := by
      refine Finset.sum_bij (fun e' _ => ⟨liftE e'.1, hlift_mem e'⟩) ?_ ?_ ?_ ?_
      · intro e' _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun x hx => ?_⟩
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact (Finset.mem_sdiff.mp (emb k).2).2
      · intro e1 _ e2 _ heq
        ext1; exact Finset.image_injective hlift_inj (congrArg Subtype.val heq)
      · intro e he
        have hdC : Disjoint e.1 C := (Finset.mem_filter.mp he).2
        let e' : Finset (Fin (K - T)) := Finset.univ.filter (fun k => (emb k).1 ∈ e.1)
        have hlift_eq : liftE e' = e.1 := by
          ext x
          simp only [liftE, Finset.mem_image, e', Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro hx
            have hxHC : x ∈ HC := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdC hx⟩
            exact ⟨emb.symm ⟨x, hxHC⟩, by simpa using hx, by simp⟩
        have he'_mem : e' ∈ (Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))) := by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          have h1 := Finset.card_image_of_injective e' hlift_inj
          change (liftE e').card = e'.card at h1
          rw [hlift_eq, (Finset.mem_powersetCard.mp e.2).2] at h1
          exact h1.symm
        exact ⟨⟨e', he'_mem⟩, Finset.mem_univ _, Subtype.ext hlift_eq⟩
      · intro _ _; rfl
    linarith
  have hcomb : (Nat.choose (K - T) S : ℝ) * (S : ℝ) = a * ((K - T : ℕ) : ℝ) := by
    dsimp only [a, aVal]
    have hnat : Nat.choose (K - T) S * S = Nat.choose (K - T - 1) (S - 1) * (K - T) := by
      have := mul_choose_succ (K - T - 1) (S - 1)
      rw [show K - T - 1 + 1 = K - T by omega, show S - 1 + 1 = S by omega] at this
      linarith
    exact_mod_cast hnat
  have hM' : (a / (a - b)) * (((K - T : ℕ) : ℝ) * (sch.L : ℝ) * log2 sch.q) ≤
      ∑ e' : ↥(Finset.univ.powersetCard S : Finset (Finset (Fin (K - T)))),
        H2Cond sch.dist (Z' e') X' := by
    rw [hWeq, hpriv2] at hM; exact hM
  rw [le_div_iff₀ hLpos]
  have hsum_Hq : (∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
      (fun e => Disjoint e.1 C), Hq sch.q sch.dist (sch.Z e)) =
      (∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
        (fun e => Disjoint e.1 C), H2 sch.dist (sch.Z e)) / log2 sch.q := by
    unfold Hq; rw [Finset.sum_div]
  rw [hsum_Hq, le_div_iff₀ hqpos]
  have hmul : (Nat.choose (K - T) S : ℝ) * ((S : ℝ) / (a - b)) * (sch.L : ℝ) * log2 sch.q =
      (a / (a - b)) * (((K - T : ℕ) : ℝ) * (sch.L : ℝ) * log2 sch.q) := by
    have h1 : (Nat.choose (K - T) S : ℝ) * ((S : ℝ) / (a - b)) =
        ((Nat.choose (K - T) S : ℝ) * (S : ℝ)) / (a - b) := (mul_div_assoc _ _ _).symm
    rw [h1, hcomb]; ring
  linarith [hM', hZle, hmul]

set_option maxHeartbeats 800000 in
/-- Symmetric Round-1 converse `R_1 ≥ a / (a - b)` on `K_K^{(S)}`. -/
lemma thm_shearer_r1_converse {K U T S : ℕ} (hS2 : 2 ≤ S) (hTU : T < U) (hUK : U < K)
    (hSKT : S ≤ K - T)
    (sch : SecAggScheme (Hypergraph.completeUniform K S (by omega)) U T)
    {R1 R2 RZ : ℝ} (hach : sch.AchievesCommonRates R1 R2 RZ) :
    (aVal (K - T) S : ℝ) / ((aVal (K - T) S : ℝ) - (bVal (K - T) (U - T) S : ℝ)) ≤ R1 := by
  set a : ℝ := (aVal (K - T) S : ℝ)
  set b : ℝ := (bVal (K - T) (U - T) S : ℝ)
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hLpos : (0 : ℝ) < (sch.L : ℝ) := Nat.cast_pos.mpr sch.hL
  have hLqpos : 0 < (sch.L : ℝ) * log2 sch.q := mul_pos hLpos hqpos
  have hn2 : 2 ≤ K - T := by omega
  have hd1 : 1 ≤ U - T := by omega
  have hdn : U - T ≤ (K - T) - 1 := by omega
  have hba : b < a := by
    dsimp only [a, b]; exact_mod_cast bVal_lt_aVal hn2 hd1 hdn hS2 hSKT
  have hTK : T ≤ (Finset.univ : Finset (Fin K)).card := by simp; omega
  obtain ⟨C, _, hC⟩ := Finset.exists_subset_card_eq hTK
  let HC := Hypergraph.honestUsers C
  have hHC_pos : HC.Nonempty := Finset.card_pos.mp (by simp [HC, Hypergraph.honestUsers, Finset.card_sdiff, hC]; omega)
  obtain ⟨i, hiHC⟩ := hHC_pos
  have hiC : i ∉ C := (Finset.mem_sdiff.mp hiHC).2
  let Eic := (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
    (fun e => Disjoint e.1 C ∧ i ∈ e.1)
  let eqv : ↥Eic ≃ Fin Eic.card := Fintype.equivFinOfCardEq (Fintype.card_coe Eic)
  let f : Finset (Fin Eic.card) → ℝ := fun J =>
    H2Cond sch.dist (sch.X i) (fun ω =>
      (sch.W i ω, sch.D C ω,
        restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) Jᶜ ω))
  have hf_poly : IsPolymatroid Eic.card f :=
    sch.H2Cond_complement_isPolymatroid C i
  have hf_univ_le : f Finset.univ ≤ R1 * ((sch.L : ℝ) * log2 sch.q) := by
    have h1 : f Finset.univ ≤ H2 sch.dist (sch.X i) := H2Cond_le sch.dist (sch.X i) _
    have h2 := hach.2.1 i
    unfold Hq at h2
    rw [div_le_iff₀ hLpos, div_le_iff₀ hqpos] at h2
    linarith
  let Bs := (HC.erase i).powersetCard (U - T)
  have hBs_card : Bs.card = Nat.choose (K - T - 1) (U - T) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hiHC]
    simp [HC, Hypergraph.honestUsers, Finset.card_sdiff, hC]
  have hBs_pos : (0 : ℝ) < (Bs.card : ℝ) := by
    rw [hBs_card]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let DB (B : ↥Bs) : Finset (Fin Eic.card) :=
    Finset.univ.filter (fun j => Disjoint (eqv.symm j).1.1 B.1)
  -- Round-1 privacy implies f(univ) = H(X_i | D_C)
  have hf_univ_eq : f Finset.univ = H2Cond sch.dist (sch.X i) (sch.D C) := by
    have hpriv := (sch.lem_prelim_round1_privacy hach.1 hTU hUK C (le_of_eq hC)).1
    unfold IqCond at hpriv
    have hpriv2 : I2Cond sch.dist (sch.WSet HC) sch.XAll (sch.D C) = 0 :=
      (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
    have hWX_ind : I2Cond sch.dist (sch.W i) (sch.X i) (sch.D C) = 0 := by
      have hge := I2Cond_nonneg sch.dist (sch.W i) (sch.X i) (sch.D C)
      have h1 : I2Cond sch.dist (sch.W i) (sch.X i) (sch.D C) ≤
          I2Cond sch.dist (sch.WSet HC) (sch.X i) (sch.D C) := by
        rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet HC), I2Cond_eq_sub, I2Cond_eq_sub]
        have hsub := H2Cond_comp_right_le sch.dist (sch.X i)
          (fun ω => (sch.WSet HC ω, sch.D C ω)) (fun p => (p.1 ⟨i, hiHC⟩, p.2))
        change H2Cond sch.dist (sch.X i) (fun ω => (sch.WSet HC ω, sch.D C ω)) ≤
          H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω)) at hsub
        linarith
      have h2 : I2Cond sch.dist (sch.WSet HC) (sch.X i) (sch.D C) ≤
          I2Cond sch.dist (sch.WSet HC) sch.XAll (sch.D C) := by
        rw [I2Cond_eq_sub, I2Cond_eq_sub]
        have hsub := H2Cond_comp_right_le sch.dist (sch.WSet HC)
          (fun ω => (sch.XAll ω, sch.D C ω)) (fun p => (p.1 i, p.2))
        change H2Cond sch.dist (sch.WSet HC) (fun ω => (sch.XAll ω, sch.D C ω)) ≤
          H2Cond sch.dist (sch.WSet HC) (fun ω => (sch.X i ω, sch.D C ω)) at hsub
        linarith
      linarith
    rw [I2Cond_comm, I2Cond_eq_sub] at hWX_ind
    have h1 : f Finset.univ = H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω)) := by
      dsimp only [f]
      apply le_antisymm
      · exact H2Cond_comp_right_le sch.dist (sch.X i)
          (fun ω => (sch.W i ω, sch.D C ω,
            restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) (Finset.univ)ᶜ ω))
          (fun t => (t.1, t.2.1))
      · let inv : ((Fin sch.L → sch.F) ×
            ((∀ _ : ↥C, Fin sch.L → sch.F) ×
              (∀ e : {e : {e // e ∈ (Hypergraph.completeUniform K S (by omega)).edges} //
                e.1 ∈ (Hypergraph.completeUniform K S (by omega)).colludingEdges C}, sch.KeyType e.1))) →
            ((Fin sch.L → sch.F) ×
              ((∀ _ : ↥C, Fin sch.L → sch.F) ×
                (∀ e : {e : {e // e ∈ (Hypergraph.completeUniform K S (by omega)).edges} //
                  e.1 ∈ (Hypergraph.completeUniform K S (by omega)).colludingEdges C}, sch.KeyType e.1)) ×
              (∀ j : ↥((Finset.univ : Finset (Fin Eic.card))ᶜ), sch.KeyType (eqv.symm j.1).1)) :=
          fun t => (t.1, t.2, fun j => absurd j.2 (by simp))
        have hc : (fun ω => (sch.W i ω, sch.D C ω,
            restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) (Finset.univ)ᶜ ω)) =
            inv ∘ (fun ω => (sch.W i ω, sch.D C ω)) := by
          funext ω; refine Prod.ext rfl (Prod.ext rfl ?_)
          funext j; exact absurd j.2 (by simp)
        have := H2Cond_comp_right_le sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω)) inv
        rwa [← hc] at this
    linarith
  have hdrop : ∀ B : ↥Bs, (sch.L : ℝ) * log2 sch.q + f (DB B) ≤ f Finset.univ := by
    intro B
    have hB_sub : B.1 ⊆ HC.erase i := (Finset.mem_powersetCard.mp B.2).1
    have hB_card : B.1.card = U - T := (Finset.mem_powersetCard.mp B.2).2
    have hdet := sch.drop_i_determinacy hach.1.1 C hC i hiC B.1 hB_sub hB_card hTU
    unfold HqCond at hdet
    have hdet2 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω,
        restrictTuple (fun e ω => sch.Z e ω)
          (Finset.univ.filter (fun e : {e // e ∈ (Hypergraph.completeUniform K S (by omega)).edges} =>
            Disjoint e.1 C ∧ i ∈ e.1 ∧ ¬ Disjoint e.1 B.1)) ω)) = 0 :=
      (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
    let ZM (ω : sch.Omega) :=
      restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) (DB B)ᶜ ω
    have hle_ZM : H2Cond sch.dist (sch.X i) (fun ω => (sch.D C ω, ZM ω)) ≤
        H2Cond sch.dist (sch.X i) (sch.D C) :=
      H2Cond_comp_right_le sch.dist (sch.X i) _ Prod.fst
    have hW_ind : H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, ZM ω)) = (sch.L : ℝ) * log2 sch.q := by
      let dIdx := SecAggScheme.DIdx (Hypergraph.completeUniform K S (by omega)) C ∪
        ((DB B)ᶜ).image (fun j => Sum.inr (eqv.symm j).1)
      have hdisj : Disjoint ({Sum.inl i} : Finset (PrimIdx (Hypergraph.completeUniform K S (by omega)))) dIdx := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_union.mp h1 with h3 | h4
          · rcases Finset.mem_image.mp h3 with ⟨k, hk, heq⟩; cases heq; exact hiC hk
          · rcases Finset.mem_image.mp h4 with ⟨_, _, heq⟩; cases heq
        · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
      let fW : (∀ idx : ↥({Sum.inl i} : Finset (PrimIdx (Hypergraph.completeUniform K S (by omega)))),
          sch.PrimCoord idx.1) → (Fin sch.L → sch.F) :=
        fun p => p ⟨Sum.inl i, Finset.mem_singleton_self _⟩
      let fDZ : (∀ idx : ↥dIdx, sch.PrimCoord idx.1) →
          (((∀ _ : ↥C, Fin sch.L → sch.F) ×
            (∀ e : {e : ↥(Hypergraph.completeUniform K S (by omega)).edges //
              e.1 ∈ (Hypergraph.completeUniform K S (by omega)).colludingEdges C}, sch.KeyType e.1)) ×
            (∀ j : ↥((DB B)ᶜ), sch.KeyType (eqv.symm j.1).1)) :=
        fun p =>
          ((fun k => p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩,
            fun e => p ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩)))⟩),
           fun j => p ⟨Sum.inr (eqv.symm j.1).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩)
      have hind := I2Cond_piDist_eq_zero sch.primDist {Sum.inl i} dIdx ∅
        (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]) fW fDZ
      rw [← sch.dist_eq_piDist] at hind
      change I2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, ZM ω))
        (restrictTuple (fun idx (ω : sch.Omega) => ω idx) ∅) = 0 at hind
      rw [I2Cond_eq_sub, sch.H2Cond_empty_prim, sch.H2Cond_pair_empty_prim] at hind
      have hW := sch.Hq_W i
      unfold Hq at hW
      have hW2 : H2 sch.dist (sch.W i) = (sch.L : ℝ) * log2 sch.q :=
        (div_eq_iff (ne_of_gt hqpos)).mp hW
      linarith
    have hdet_ZM : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, ZM ω))) = 0 := by
      let Mtarget := (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
        (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ ¬ Disjoint e.1 B.1)
      let proj : (sch.XType i ×
          (((∀ _ : ↥C, Fin sch.L → sch.F) ×
            (∀ e : {e : {e // e ∈ (Hypergraph.completeUniform K S (by omega)).edges} //
              e.1 ∈ (Hypergraph.completeUniform K S (by omega)).colludingEdges C}, sch.KeyType e.1)) ×
            (∀ j : ↥((DB B)ᶜ), sch.KeyType (eqv.symm j.1).1))) →
          (sch.XType i ×
            ((∀ _ : ↥C, Fin sch.L → sch.F) ×
              (∀ e : {e : {e // e ∈ (Hypergraph.completeUniform K S (by omega)).edges} //
                e.1 ∈ (Hypergraph.completeUniform K S (by omega)).colludingEdges C}, sch.KeyType e.1)) ×
            (∀ e : ↥Mtarget, sch.KeyType e.1)) := fun p =>
        (p.1, p.2.1, fun e =>
          have heEic : e.1 ∈ Eic := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp e.2).2.1, (Finset.mem_filter.mp e.2).2.2.1⟩
          have hmem : eqv ⟨e.1, heEic⟩ ∈ (DB B)ᶜ := by
            simp [DB, Equiv.symm_apply_apply, (Finset.mem_filter.mp e.2).2.2.2]
          (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, heEic⟩)) ▸
            p.2.2 ⟨eqv ⟨e.1, heEic⟩, hmem⟩)
      have hcomp : (fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun e ω => sch.Z e ω) Mtarget ω)) =
          proj ∘ (fun ω => (sch.X i ω, (sch.D C ω, ZM ω))) := by
        funext ω; refine Prod.ext rfl (Prod.ext rfl ?_); funext e
        dsimp [proj, restrictTuple, ZM]
        have heEic : e.1 ∈ Eic := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp e.2).2.1, (Finset.mem_filter.mp e.2).2.2.1⟩
        exact (eqRec_apply (fun x => sch.Z x ω) (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, heEic⟩))).symm
      have hle := H2Cond_comp_right_le sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, ZM ω))) proj
      have hge := H2Cond_nonneg sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, ZM ω)))
      rw [← hcomp] at hle; linarith [hdet2]
    have hc1 := H2Cond_pair_left sch.dist (sch.W i) (sch.X i) (fun ω => (sch.D C ω, ZM ω))
    have hc2 := H2Cond_pair_left sch.dist (sch.X i) (sch.W i) (fun ω => (sch.D C ω, ZM ω))
    have hcomm : H2Cond sch.dist (fun ω => (sch.W i ω, sch.X i ω)) (fun ω => (sch.D C ω, ZM ω)) =
        H2Cond sch.dist (fun ω => (sch.X i ω, sch.W i ω)) (fun ω => (sch.D C ω, ZM ω)) := by
      unfold H2Cond; congr 1
      exact H2_eq_of_bij sch.dist _ _
        { toFun := fun t => ((t.1.2, t.1.1), t.2)
          invFun := fun t => ((t.1.2, t.1.1), t.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } (fun _ => rfl)
    have hfeq : H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, (sch.D C ω, ZM ω))) = f (DB B) := rfl
    linarith
  let wB : ↥Bs → ℝ := fun _ => (1 : ℝ) / (Bs.card : ℝ)
  have hcov_B : ∀ j : Fin Eic.card, (b / a) ≤ ∑ B : ↥Bs, if j ∈ DB B then wB B else 0 := by
    intro j
    have he := (eqv.symm j).2
    have hdC : Disjoint (eqv.symm j).1.1 C := (Finset.mem_filter.mp he).2.1
    have hi_e : i ∈ (eqv.symm j).1.1 := (Finset.mem_filter.mp he).2.2
    have he_card : (eqv.symm j).1.1.card = S := (Finset.mem_powersetCard.mp (eqv.symm j).1.2).2
    have hfilt : (Bs.filter (fun B => Disjoint (eqv.symm j).1.1 B)).card =
        Nat.choose (K - T - S) (U - T) := by
      have hf : Bs.filter (fun B => Disjoint (eqv.symm j).1.1 B) =
          (HC \ (eqv.symm j).1.1).powersetCard (U - T) := by
        ext B
        simp only [Bs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
        constructor
        · rintro ⟨⟨hsub, hcard⟩, hdisj⟩
          exact ⟨⟨hsub.trans (Finset.erase_subset _ _), hdisj.symm⟩, hcard⟩
        · rintro ⟨⟨hsub, hdisj⟩, hcard⟩
          refine ⟨⟨?_, hcard⟩, hdisj.symm⟩
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hi_e), hsub hx⟩
      have he_sub : (eqv.symm j).1.1 ⊆ HC := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdC hx⟩
      rw [hf, Finset.card_powersetCard, Finset.card_sdiff_of_subset he_sub, he_card]
      simp [HC, Hypergraph.honestUsers, Finset.card_sdiff, hC]
    have hsum_ite : (∑ B : ↥Bs, if j ∈ DB B then wB B else 0) =
        ((Bs.filter (fun B => Disjoint (eqv.symm j).1.1 B)).card : ℝ) / (Bs.card : ℝ) := by
      have hiff : ∀ B : ↥Bs, (j ∈ DB B) ↔ Disjoint (eqv.symm j).1.1 B.1 := fun B => by simp [DB]
      simp_rw [hiff, wB]
      rw [← Finset.sum_filter]
      have hcf : (Finset.univ.filter (fun B : ↥Bs => Disjoint (eqv.symm j).1.1 B.1)).card =
          (Bs.filter (fun B => Disjoint (eqv.symm j).1.1 B)).card := by
        refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
        · intro B hB; exact Finset.mem_filter.mpr ⟨B.2, (Finset.mem_filter.mp hB).2⟩
        · intro B1 _ B2 _ h; exact Subtype.ext h
        · intro B hB; rcases Finset.mem_filter.mp hB with ⟨h1, h2⟩
          exact ⟨⟨B, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
      rw [Finset.sum_const, hcf, nsmul_eq_mul, mul_one_div]
    rw [hsum_ite, hfilt, hBs_card]
    have ha_pos : 0 < a := Nat.cast_pos.mpr (aVal_pos hS2 hSKT)
    have hBs_pos' : (0 : ℝ) < (Nat.choose (K - T - 1) (U - T) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    apply le_of_eq
    rw [div_eq_div_iff (ne_of_gt ha_pos) (ne_of_gt hBs_pos')]
    have hsym := choose_disjoint_symm (n := K - T) (d := U - T) (S := S) hS2 hSKT hdn
    have hsymR : (Nat.choose (K - T - 1) (S - 1) : ℝ) * (Nat.choose (K - T - S) (U - T) : ℝ) =
        (Nat.choose (K - T - 1) (U - T) : ℝ) * (Nat.choose (K - T - (U - T) - 1) (S - 1) : ℝ) := by
      exact_mod_cast hsym
    dsimp only [a, b, aVal, bVal] at hsymR ⊢
    linarith
  have hsh := polymatroid_shearer_weighted hf_poly DB wB (fun _ => by positivity) (b / a) hcov_B
  have havg : (sch.L : ℝ) * log2 sch.q + (b / a) * f Finset.univ ≤ f Finset.univ := by
    have hsum_drop := Finset.sum_le_sum (s := (Finset.univ : Finset ↥Bs)) fun B _ =>
      mul_le_mul_of_nonneg_left (hdrop B) (show 0 ≤ wB B by positivity)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_drop
    have hw1 : ∑ B : ↥Bs, wB B = 1 := by
      simp [wB, Finset.sum_const, nsmul_eq_mul, ne_of_gt hBs_pos]
    rw [hw1, one_mul] at hsum_drop
    linarith
  exact shearer_drop_bound hLqpos (Nat.cast_nonneg _) hba havg hf_univ_le

/-- **Theorem 2 Part 2 (`thm:shearer-converse`)**: Symmetric Round-1, per-coalition key sum,
    per-group key rate `R_Z`, and total source key rate converses on `K_K^{(S)}`. -/
theorem thm_shearer_symmetric_converses {K U T S : ℕ} (hS2 : 2 ≤ S) (hTU : T < U) (hUK : U < K)
    (hSKT : S ≤ K - T)
    (sch : SecAggScheme (Hypergraph.completeUniform K S (by omega)) U T)
    {R1 R2 RZ : ℝ} (hach : sch.AchievesCommonRates R1 R2 RZ) :
    let a : ℝ := (aVal (K - T) S : ℝ)
    let b : ℝ := (bVal (K - T) (U - T) S : ℝ)
    (a / (a - b) ≤ R1) ∧
    (∀ C : Finset (Fin K), C.card = T →
      (Nat.choose (K - T) S : ℝ) * ((S : ℝ) / (a - b)) ≤
        (∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
          (fun e => Disjoint e.1 C), Hq sch.q sch.dist (sch.Z e)) / (sch.L : ℝ)) ∧
    ((S : ℝ) / (a - b) ≤ RZ) ∧
    ((Nat.choose K S : ℝ) * ((S : ℝ) / (a - b)) ≤ sch.totalKeyRate) := by
  intro a b
  have hcoal := fun C hC => thm_shearer_coalition_key_converse hS2 hTU hUK hSKT sch hach.1 C hC
  have hR1 := thm_shearer_r1_converse hS2 hTU hUK hSKT sch hach
  have htotal : (Nat.choose K S : ℝ) * ((S : ℝ) / (a - b)) ≤ sch.totalKeyRate := by
    let Cs := (Finset.univ : Finset (Fin K)).powersetCard T
    have hCs_card : Cs.card = Nat.choose K T := by simp [Cs, Finset.card_powersetCard]
    have hsum_C : (Nat.choose K T : ℝ) * ((Nat.choose (K - T) S : ℝ) * ((S : ℝ) / (a - b))) ≤
        ∑ C ∈ Cs, (∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
          (fun e => Disjoint e.1 C), Hq sch.q sch.dist (sch.Z e)) / (sch.L : ℝ) := by
      calc _ = ∑ _C ∈ Cs, ((Nat.choose (K - T) S : ℝ) * ((S : ℝ) / (a - b))) := by
            rw [Finset.sum_const, hCs_card, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun C hC => hcoal C (Finset.mem_powersetCard.mp hC).2
    have hswap : (∑ C ∈ Cs, (∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
        (fun e => Disjoint e.1 C), Hq sch.q sch.dist (sch.Z e)) / (sch.L : ℝ)) =
        (Nat.choose (K - S) T : ℝ) * sch.totalKeyRate := by
      rw [← Finset.sum_div]
      unfold SecAggScheme.totalKeyRate
      rw [← mul_div_assoc]
      congr 1
      have h1 : ∀ C ∈ Cs,
          (∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
            (fun e => Disjoint e.1 C), Hq sch.q sch.dist (sch.Z e)) =
          ∑ e : ↥(Hypergraph.completeUniform K S (by omega)).edges,
            if Disjoint e.1 C then Hq sch.q sch.dist (sch.Z e) else 0 :=
        fun C _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr (by ext; simp) fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_e : (Cs.filter (fun C => Disjoint e.1 C)).card = Nat.choose (K - S) T := by
        have hf : Cs.filter (fun C => Disjoint e.1 C) = (Finset.univ \ e.1).powersetCard T := by
          ext C; simp only [Cs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, Finset.subset_sdiff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
        rw [hf, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ e.1),
            Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp e.2).2]
      rw [hcard_e]
    have hbin : Nat.choose K T * Nat.choose (K - T) S = Nat.choose K S * Nat.choose (K - S) T := by
      have h1 := Nat.choose_mul (n := K) (k := T + S) (s := T) (Nat.le_add_right _ _)
      have h2 := Nat.choose_mul (n := K) (k := T + S) (s := S) (Nat.le_add_left _ _)
      have hsym : Nat.choose (T + S) T = Nat.choose (T + S) S := by
        have := (Nat.choose_symm (show T ≤ T + S by omega)).symm
        rwa [show T + S - T = S by omega] at this
      rw [show T + S - T = S by omega] at h1
      rw [show T + S - S = T by omega, ← hsym] at h2
      linarith
    have hbinR : (Nat.choose K T : ℝ) * (Nat.choose (K - T) S : ℝ) =
        (Nat.choose K S : ℝ) * (Nat.choose (K - S) T : ℝ) := by exact_mod_cast hbin
    have hpos : (0 : ℝ) < (Nat.choose (K - S) T : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [hswap] at hsum_C
    have hmul : (Nat.choose (K - S) T : ℝ) * ((Nat.choose K S : ℝ) * ((S : ℝ) / (a - b))) ≤
        (Nat.choose (K - S) T : ℝ) * sch.totalKeyRate := by
      calc (Nat.choose (K - S) T : ℝ) * ((Nat.choose K S : ℝ) * ((S : ℝ) / (a - b)))
        _ = ((Nat.choose K S : ℝ) * (Nat.choose (K - S) T : ℝ)) * ((S : ℝ) / (a - b)) := by ring
        _ = ((Nat.choose K T : ℝ) * (Nat.choose (K - T) S : ℝ)) * ((S : ℝ) / (a - b)) := by rw [← hbinR]
        _ = (Nat.choose K T : ℝ) * ((Nat.choose (K - T) S : ℝ) * ((S : ℝ) / (a - b))) := by ring
        _ ≤ _ := hsum_C
    exact le_of_mul_le_mul_left hmul hpos
  have hRZ : (S : ℝ) / (a - b) ≤ RZ := by
    have hle_tot : sch.totalKeyRate ≤ (Nat.choose K S : ℝ) * RZ := by
      unfold SecAggScheme.totalKeyRate
      rw [Finset.sum_div]
      refine (Finset.sum_le_sum fun e _ => hach.2.2.2 e).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      simp [Hypergraph.completeUniform]
    have hpos : (0 : ℝ) < (Nat.choose K S : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact le_of_mul_le_mul_left (le_trans htotal hle_tot) hpos
  exact ⟨hR1, hcoal, hRZ, htotal⟩

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
