import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Boolean Matrix Positive-Column Bound and Strictness (Lemma 1)

Formalizes Lemma 1 (`lem:schwarz`, following Schwarz 1986) of the paper:
for an `n × n` Boolean matrix `D` (`n ≥ 2`) with no zero row and finite positive-column
exponent `w_1(D) < ∞`:
1. `w_1(D) ≤ n^2 - 3*n + 3`.
2. If `n ≥ 3` and `D` is reducible (not strongly connected), then `w_1(D) < n^2 - 3*n + 3`.
3. If `D` is irreducible (strongly connected) and contains a directed cycle of length
   `1 ≤ s ≤ n - 1`, then `w_1(D) ≤ 1 + s * (n - 2)` (and `< n^2 - 3*n + 3` when `n ≥ 3`
   and `s ≤ n - 2`).
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.BoolMat

/-- An `n × n` Boolean matrix indexed by `Fin n`. -/
abbrev BoolMat (n : ℕ) := Fin n → Fin n → Bool

/-- Identity Boolean matrix. -/
def bmId (n : ℕ) : BoolMat n := fun i j => decide (i = j)

/-- Boolean matrix multiplication: `(M * N)_{i, k} = ⋁_j (M_{i, j} ∧ N_{j, k})`. -/
def bmMul {n : ℕ} (A B : BoolMat n) : BoolMat n :=
  fun i k => decide (∃ j : Fin n, A i j = true ∧ B j k = true)

/-- Boolean matrix power `D^k`. -/
def bmPow {n : ℕ} (D : BoolMat n) : ℕ → BoolMat n
  | 0 => bmId n
  | k + 1 => bmMul (bmPow D k) D

/-- `D` has no all-zero row (every vertex has out-degree ≥ 1). -/
def HasNoZeroRow {n : ℕ} (D : BoolMat n) : Prop :=
  ∀ i : Fin n, ∃ j : Fin n, D i j = true

/-- `M` has an all-ones column. -/
def HasPosCol {n : ℕ} (M : BoolMat n) : Prop :=
  ∃ v : Fin n, ∀ u : Fin n, M u v = true

/-- Subset `Y` covers every row of `M`. -/
def RowCoveredBy {n : ℕ} (M : BoolMat n) (Y : Finset (Fin n)) : Prop :=
  ∀ u : Fin n, ∃ y ∈ Y, M u y = true

/-- Reachability in `D` (existence of a directed walk of length `≥ 0`). -/
def Reachable {n : ℕ} (D : BoolMat n) (u v : Fin n) : Prop :=
  ∃ k : ℕ, bmPow D k u v = true

/-- `D` is irreducible (its digraph is strongly connected). -/
def IsStronglyConnected {n : ℕ} (D : BoolMat n) : Prop :=
  ∀ u v : Fin n, Reachable D u v

/-- `D` has a directed closed walk (cycle) of length `s ≥ 1`. -/
def HasCycleOfLen {n : ℕ} (D : BoolMat n) (s : ℕ) : Prop :=
  1 ≤ s ∧ ∃ v : Fin n, bmPow D s v v = true

lemma bmId_apply {n : ℕ} (i j : Fin n) : bmId n i j = true ↔ i = j := by
  simp [bmId]

lemma bmMul_apply {n : ℕ} (A B : BoolMat n) (i k : Fin n) :
    bmMul A B i k = true ↔ ∃ j : Fin n, A i j = true ∧ B j k = true := by
  simp [bmMul]

lemma bmMul_assoc {n : ℕ} (A B C : BoolMat n) :
    bmMul (bmMul A B) C = bmMul A (bmMul B C) := by
  funext i l
  apply Bool.eq_iff_iff.mpr
  simp only [bmMul_apply]
  constructor
  · rintro ⟨k, ⟨j, hij, hjk⟩, hkl⟩; exact ⟨j, hij, k, hjk, hkl⟩
  · rintro ⟨j, hij, k, hjk, hkl⟩; exact ⟨k, ⟨j, hij, hjk⟩, hkl⟩

lemma bmId_mul {n : ℕ} (A : BoolMat n) : bmMul (bmId n) A = A := by
  funext i k
  apply Bool.eq_iff_iff.mpr
  simp [bmMul_apply, bmId_apply]

lemma bmMul_id {n : ℕ} (A : BoolMat n) : bmMul A (bmId n) = A := by
  funext i k
  apply Bool.eq_iff_iff.mpr
  simp [bmMul_apply, bmId_apply]

lemma bmPow_zero {n : ℕ} (D : BoolMat n) : bmPow D 0 = bmId n := rfl

lemma bmPow_one {n : ℕ} (D : BoolMat n) : bmPow D 1 = D := by
  simp [bmPow, bmId_mul]

lemma bmPow_succ {n : ℕ} (D : BoolMat n) (k : ℕ) :
    bmPow D (k + 1) = bmMul (bmPow D k) D := rfl

lemma bmPow_add {n : ℕ} (D : BoolMat n) (a b : ℕ) :
    bmPow D (a + b) = bmMul (bmPow D a) (bmPow D b) := by
  induction b with
  | zero => simp [bmPow_zero, bmMul_id]
  | succ b ih =>
    rw [← Nat.add_assoc, bmPow_succ, ih, bmPow_succ, bmMul_assoc]

lemma bmPow_succ' {n : ℕ} (D : BoolMat n) (k : ℕ) :
    bmPow D (k + 1) = bmMul D (bmPow D k) := by
  rw [Nat.add_comm, bmPow_add, bmPow_one]

lemma bmPow_hasNoZeroRow {n : ℕ} {D : BoolMat n} (hD : HasNoZeroRow D) (k : ℕ) :
    HasNoZeroRow (bmPow D k) := by
  induction k with
  | zero => intro i; exact ⟨i, by simp [bmPow, bmId]⟩
  | succ k ih =>
    intro i
    obtain ⟨j, hj⟩ := ih i
    obtain ⟨l, hl⟩ := hD j
    exact ⟨l, (bmMul_apply _ _ _ _).mpr ⟨j, hj, hl⟩⟩

lemma posCol_mono {n : ℕ} {D : BoolMat n} (hD : HasNoZeroRow D) {k t : ℕ} {v : Fin n}
    (hk : ∀ u, bmPow D k u v = true) (hle : k ≤ t) :
    ∀ u, bmPow D t u v = true := by
  intro u
  have ht : t = (t - k) + k := by omega
  rw [ht, bmPow_add, bmMul_apply]
  obtain ⟨u', hu'⟩ := bmPow_hasNoZeroRow hD (t - k) u
  exact ⟨u', hu', hk u'⟩

/-- Walk representation of `bmPow D k u v = true`: a sequence `c : Fin (k + 1) → Fin n`
    from `u` to `v` with `D (c i) (c (i+1)) = true`. -/
lemma bmPow_iff_exists_walk {n : ℕ} (D : BoolMat n) (k : ℕ) (u v : Fin n) :
    bmPow D k u v = true ↔
      ∃ c : Fin (k + 1) → Fin n, c 0 = u ∧ c ⟨k, Nat.lt_succ_self k⟩ = v ∧
        ∀ i : Fin k, D (c i.castSucc) (c i.succ) = true := by
  induction k generalizing v with
  | zero =>
    simp only [bmPow_zero, bmId_apply]
    constructor
    · rintro rfl
      exact ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨c, h0, h1, _⟩
      exact h0.symm.trans h1
  | succ k ih =>
    rw [bmPow_succ, bmMul_apply]
    constructor
    · rintro ⟨w, hkw, hD⟩
      obtain ⟨c, h0, h1, hstep⟩ := (ih w).mp hkw
      refine ⟨Fin.snoc c v, ?_, ?_, ?_⟩
      · simp [Fin.snoc, h0]
      · simp [Fin.snoc]
      · intro i
        by_cases hi : (i : ℕ) < k
        · have h1' : (i.castSucc : Fin (k + 2)) = (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc := by ext; simp
          have h2' : (i.succ : Fin (k + 2)) = (⟨i.1 + 1, by omega⟩ : Fin (k + 1)).castSucc := by ext; simp
          rw [h1', h2', Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hstep ⟨i.1, hi⟩
        · have hik : i.1 = k := by omega
          have h1' : (i.castSucc : Fin (k + 2)) = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := by
            ext; simp [hik]
          have h2' : (i.succ : Fin (k + 2)) = Fin.last (k + 1) := by
            ext; simp [hik]
          rw [h1', h2', Fin.snoc_castSucc, Fin.snoc_last, h1]
          exact hD
    · rintro ⟨c, h0, h1, hstep⟩
      refine ⟨c ⟨k, by omega⟩, ?_, ?_⟩
      · rw [ih]
        refine ⟨fun i => c i.castSucc, h0, rfl, fun i => hstep i.castSucc⟩
      · have := hstep ⟨k, Nat.lt_succ_self k⟩
        simpa [Fin.castSucc, Fin.succ, h1] using this

/-- If `Reachable D u v`, then there is a path from `u` to `v` of length at most `n - 1`. -/
lemma reachable_le_sub_one {n : ℕ} {D : BoolMat n} {u v : Fin n} (h : Reachable D u v) :
    ∃ k ≤ n - 1, bmPow D k u v = true := by
  classical
  let k := Nat.find h
  have hk : bmPow D k u v = true := Nat.find_spec h
  refine ⟨k, ?_, hk⟩
  by_contra hgt
  have hkn : n ≤ k := by omega
  obtain ⟨c, h0, h1, hstep⟩ := (bmPow_iff_exists_walk D k u v).mp hk
  -- Pigeonhole on `c : Fin (k + 1) → Fin n` since `k + 1 > n`
  have hnotinj : ¬ Function.Injective c := by
    intro hinj
    have := Fintype.card_le_of_injective c hinj
    simp at this
    omega
  unfold Function.Injective at hnotinj
  push_neg at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  -- Excise the segment `[i, j)` to get a shorter walk of length `k - (j - i) < k`
  set k' := k - (j.1 - i.1)
  have hk'_lt : k' < k := by omega
  have hwalk' : bmPow D k' u v = true := by
    rw [bmPow_iff_exists_walk]
    let c' : Fin (k' + 1) → Fin n := fun t =>
      if ht : t.1 ≤ i.1 then c ⟨t.1, by omega⟩
      else c ⟨t.1 + (j.1 - i.1), by omega⟩
    refine ⟨c', ?_, ?_, ?_⟩
    · simp [c', h0]
    · simp only [c']
      split_ifs with hle
      · have : k' = i.1 := by omega
        have hj' : j = ⟨k, Nat.lt_succ_self k⟩ := by ext; simp; omega
        have hi_eq : (⟨k', by omega⟩ : Fin (k + 1)) = i := by ext; omega
        rw [hi_eq, hij, hj', h1]
      · have hEq : (⟨k' + (j.1 - i.1), by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := by
          ext; simp [k']; omega
        rw [hEq, h1]
    · intro t
      simp only [c', Fin.val_castSucc, Fin.val_succ]
      by_cases ht1 : t.1 + 1 ≤ i.1
      · have ht0 : t.1 ≤ i.1 := by omega
        rw [dif_pos ht0, dif_pos ht1]
        exact hstep ⟨t.1, by omega⟩
      · by_cases ht0 : t.1 ≤ i.1
        · have hti : t.1 = i.1 := by omega
          rw [dif_pos ht0, dif_neg ht1]
          have hEq1 : (⟨t.1, by omega⟩ : Fin (k + 1)) = i := by ext; exact hti
          have hEq2 : (⟨t.1 + 1 + (j.1 - i.1), by omega⟩ : Fin (k + 1)) = (⟨j.1, by omega⟩ : Fin k).succ := by
            ext; simp [Fin.succ]; omega
          rw [hEq1, hij, hEq2]
          exact hstep ⟨j.1, by omega⟩
        · rw [dif_neg ht0, dif_neg ht1]
          have hstep' := hstep ⟨t.1 + (j.1 - i.1), by omega⟩
          have hEq2 : (⟨t.1 + 1 + (j.1 - i.1), by omega⟩ : Fin (k + 1)) =
              (⟨t.1 + (j.1 - i.1), by omega⟩ : Fin k).succ := by
            ext; simp [Fin.succ]; omega
          rw [hEq2]
          exact hstep'
  exact Nat.find_min h hk'_lt hwalk'

/-- Irreducible matrix with an all-ones column is primitive: `D^t` is all-ones for large `t`. -/
lemma primitive_of_sc_posCol {n : ℕ} {D : BoolMat n} (hsc : IsStronglyConnected D)
    (hD : HasNoZeroRow D) {k : ℕ} (hpos : HasPosCol (bmPow D k)) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ u w : Fin n, bmPow D t u w = true := by
  obtain ⟨v0, hv0⟩ := hpos
  refine ⟨k + (n - 1), fun t ht u w => ?_⟩
  obtain ⟨d, hd, hpath⟩ := reachable_le_sub_one (hsc v0 w)
  have htk : k ≤ t - d := by omega
  have h1 : bmPow D (t - d) u v0 = true := posCol_mono hD hv0 htk u
  have hsum : (t - d) + d = t := by omega
  rw [← hsum, bmPow_add, bmMul_apply]
  exact ⟨v0, h1, hpath⟩

/-- Every strongly connected primitive matrix on `n ≥ 2` vertices has a directed cycle of
    length `1 ≤ s ≤ n - 1`. -/
lemma exists_short_cycle_of_primitive {n : ℕ} (hn : 2 ≤ n) {D : BoolMat n}
    (hsc : IsStronglyConnected D)
    (hprim : ∃ T : ℕ, ∀ t ≥ T, ∀ u w : Fin n, bmPow D t u w = true) :
    ∃ s, 1 ≤ s ∧ s ≤ n - 1 ∧ ∃ v : Fin n, bmPow D s v v = true := by
  classical
  -- Existence of some cycle of length ≥ 1
  have hex : ∃ s, 1 ≤ s ∧ ∃ v : Fin n, bmPow D s v v = true := by
    obtain ⟨T, hT⟩ := hprim
    exact ⟨max T 1, le_max_right _ _, ⟨0, by omega⟩, hT _ (le_max_left _ _) _ _⟩
  let s := Nat.find hex
  obtain ⟨hs1, v0, hv0⟩ := Nat.find_spec hex
  obtain ⟨c, hc0, hcs, hstep⟩ := (bmPow_iff_exists_walk D s v0 v0).mp hv0
  -- First, `c` is injective on `Fin s` (otherwise a shorter cycle exists)
  have hinj : Function.Injective (fun i : Fin s => c i.castSucc) := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hcy : bmPow D (j.1 - i.1) (c i.castSucc) (c i.castSucc) = true := by
      rw [bmPow_iff_exists_walk]
      refine ⟨fun t => c ⟨i.1 + t.1, by omega⟩, rfl, ?_, ?_⟩
      · dsimp only
        have : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (s + 1)) = j.castSucc := by ext; simp; omega
        rw [this]; exact hij.symm
      · intro t
        exact hstep ⟨i.1 + t.1, by omega⟩
    exact Nat.find_min hex (show j.1 - i.1 < s by omega) ⟨by omega, c i.castSucc, hcy⟩
  have hs_le : s ≤ n := by
    have := Fintype.card_le_of_injective _ hinj
    simpa using this
  -- Show `s ≠ n`; if `s = n`, `D` is strictly a single `n`-cycle, contradicting primitivity
  by_cases hsn : s = n
  · exfalso
    -- Every vertex is `c i` for a unique `i : Fin s`
    have hbij : Function.Bijective (fun i : Fin s => c i.castSucc) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hsn]⟩
    -- No chord can exist: `D (c i) (c j) = true → j.1 = (i.1 + 1) % s`
    have hno_chord : ∀ (i j : Fin s), D (c i.castSucc) (c j.castSucc) = true →
        j.1 = (i.1 + 1) % s := by
      intro i j hDij
      by_contra hne
      -- Distance from `j` to `i` along the cycle is `d = (i + s - j) % s`
      let d := (i.1 + s - j.1) % s
      have hd_lt : 1 + d < s := by
        have h1 : d < s := Nat.mod_lt _ (by omega)
        by_cases hEq : d = s - 1
        · exfalso
          have hEq' : (i.1 + s - j.1) % s = s - 1 := hEq
          have hi : i.1 < s := i.2
          have hj : j.1 < s := j.2
          by_cases hle : j.1 ≤ i.1
          · have : i.1 + s - j.1 = s + (i.1 - j.1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hEq'
            have hi1 : i.1 + 1 = s := by omega
            have hj0 : j.1 = 0 := by omega
            rw [hi1, Nat.mod_self, hj0] at hne
            exact hne rfl
          · have : i.1 + s - j.1 < s := by omega
            rw [Nat.mod_eq_of_lt this] at hEq'
            have : j.1 = i.1 + 1 := by omega
            have : (i.1 + 1) % s = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            omega
        · omega
      -- Build a closed walk from `c i` to `c i` of length `1 + d < s`
      have hcy : bmPow D (1 + d) (c i.castSucc) (c i.castSucc) = true := by
        rw [Nat.add_comm, bmPow_succ', bmMul_apply]
        refine ⟨c j.castSucc, hDij, ?_⟩
        -- Walk `d` steps along the cycle from `c j` to `c i`
        have hcycle_walk : ∀ (k : ℕ) (a : Fin s),
            bmPow D k (c a.castSucc) (c (⟨(a.1 + k) % s, Nat.mod_lt _ (by omega)⟩ : Fin s).castSucc) = true := by
          intro k
          induction k with
          | zero =>
            intro a
            simp only [bmPow_zero, bmId_apply, add_zero]
            congr 1; ext; simp [Nat.mod_eq_of_lt a.2]
          | succ k ih =>
            intro a
            rw [bmPow_succ, bmMul_apply]
            refine ⟨c (⟨(a.1 + k) % s, Nat.mod_lt _ (by omega)⟩ : Fin s).castSucc, ih a, ?_⟩
            set b := (a.1 + k) % s
            have hb : b < s := Nat.mod_lt _ (by omega)
            have hstepb := hstep ⟨b, hb⟩
            have hnext : c (⟨b, hb⟩ : Fin s).succ =
                c (⟨(a.1 + (k + 1)) % s, Nat.mod_lt _ (by omega)⟩ : Fin s).castSucc := by
              by_cases hb1 : b + 1 < s
              · have hmod : (a.1 + (k + 1)) % s = b + 1 := by
                  have : a.1 + (k + 1) = (a.1 + k) + 1 := by omega
                  rw [this, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < s)]
                  exact Nat.mod_eq_of_lt hb1
                congr 1; ext; simp [Fin.succ, hmod]
              · have hbs : b + 1 = s := by omega
                have hmod : (a.1 + (k + 1)) % s = 0 := by
                  have : a.1 + (k + 1) = (a.1 + k) + 1 := by omega
                  rw [this, Nat.add_mod, show (a.1 + k) % s = b from rfl]
                  have : (b + 1 % s) % s = (b + 1) % s := by
                    rw [Nat.mod_eq_of_lt (by omega : 1 < s)]
                  rw [this, hbs, Nat.mod_self]
                have hEq1 : (⟨b, hb⟩ : Fin s).succ = ⟨s, Nat.lt_succ_self s⟩ := by
                  ext; simp [Fin.succ, hbs]
                have hEq2 : (⟨(a.1 + (k + 1)) % s, Nat.mod_lt _ (by omega)⟩ : Fin s).castSucc = 0 := by
                  ext; simp [hmod]
                rw [hEq1, hcs, hEq2, hc0]
            rwa [hnext] at hstepb
        have hji : (j.1 + d) % s = i.1 := by
          have hi : i.1 < s := i.2
          have hj : j.1 < s := j.2
          dsimp only [d]
          by_cases hle : j.1 ≤ i.1
          · have h1 : (i.1 + s - j.1) % s = i.1 - j.1 := by
              have : i.1 + s - j.1 = s + (i.1 - j.1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show j.1 + (i.1 - j.1) = i.1 by omega, Nat.mod_eq_of_lt hi]
          · have h1 : (i.1 + s - j.1) % s = i.1 + s - j.1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, show j.1 + (i.1 + s - j.1) = s + i.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
        have hw := hcycle_walk d j
        have hEq : (⟨(j.1 + d) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = i := by
          ext; exact hji
        rwa [hEq] at hw
      exact Nat.find_min hex hd_lt ⟨by omega, c i.castSucc, hcy⟩
    -- Hence `bmPow D t (c 0) (c j) = true → j.1 = t % s`
    have hdet : ∀ (t : ℕ) (j : Fin s),
        bmPow D t (c (⟨0, by omega⟩ : Fin s).castSucc) (c j.castSucc) = true →
        j.1 = t % s := by
      intro t
      induction t with
      | zero =>
        intro j hj
        rw [bmPow_zero, bmId_apply] at hj
        have := hinj hj.symm
        simpa using congrArg Fin.val this
      | succ t ih =>
        intro j hj
        rw [bmPow_succ, bmMul_apply] at hj
        obtain ⟨w, htw, hDw⟩ := hj
        obtain ⟨i, rfl⟩ := hbij.2 w
        have hi := ih i htw
        have hji := hno_chord i j hDw
        rw [hji, hi]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    -- Contradicts primitivity since `s = n ≥ 2`
    obtain ⟨T, hT⟩ := hprim
    have h0 := hdet T ⟨0, by omega⟩ (hT T le_rfl _ _)
    have h1 := hdet T ⟨1, by omega⟩ (hT T le_rfl _ _)
    simp only at h0 h1
    omega
  · exact ⟨s, hs1, by omega, v0, hv0⟩

/-- **Lemma 1(3):** If `D` is strongly connected, has no zero row, has an all-ones column at
    some power, and has a directed cycle of length `1 ≤ s ≤ n - 1`, then `w_1(D) ≤ 1 + s * (n - 2)`. -/
theorem posColExp_le_of_cycle {n : ℕ} (hn : 2 ≤ n) {D : BoolMat n}
    (hsc : IsStronglyConnected D) (hD : HasNoZeroRow D)
    (hpos : ∃ k ≥ 1, HasPosCol (bmPow D k))
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n - 1) (hcy : ∃ v0, bmPow D s v0 v0 = true) :
    ∃ k, 1 ≤ k ∧ k ≤ 1 + s * (n - 2) ∧ HasPosCol (bmPow D k) := by
  classical
  obtain ⟨k0, _, hk0⟩ := hpos
  obtain ⟨T, hT⟩ := primitive_of_sc_posCol hsc hD hk0
  obtain ⟨v0, hv0⟩ := hcy
  obtain ⟨c, hc0, hcs, hstep⟩ := (bmPow_iff_exists_walk D s v0 v0).mp hv0
  -- Vertex set `V` of the closed walk `c`
  let V : Finset (Fin n) := Finset.univ.image (fun i : Fin s => c i.castSucc)
  have hV_card : V.card ≤ s := by
    calc V.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
      _ = s := by simp
  have hV_ne_univ : V ≠ Finset.univ := by
    intro hEq
    have := congrArg Finset.card hEq
    simp at this
    omega
  -- Pick `x ∉ V` and take a shortest path from `x` to `V` to find an arc `a → v` with `a ∉ V, v ∈ V`
  obtain ⟨x, hxV⟩ : ∃ x : Fin n, x ∉ V := by
    by_contra h
    push_neg at h
    exact hV_ne_univ (Finset.eq_univ_iff_forall.mpr h)
  have hex_to_V : ∃ d, ∃ w ∈ V, bmPow D d x w = true := by
    obtain ⟨d, hd⟩ := hsc x v0
    exact ⟨d, v0, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hc0⟩, hd⟩
  set dmin := Nat.find hex_to_V
  obtain ⟨v, hvV, hxv⟩ := Nat.find_spec hex_to_V
  change bmPow D dmin x v = true at hxv
  have hdmin_pos : 1 ≤ dmin := by
    by_contra h0
    have hd0 : dmin = 0 := by omega
    rw [hd0, bmPow_zero, bmId_apply] at hxv
    exact hxV (hxv ▸ hvV)
  -- Decompose last step of `x → v`: `a → v` with `a ∉ V`, `v ∈ V`
  have hlast : ∃ a : Fin n, a ∉ V ∧ D a v = true := by
    have hEq : dmin = (dmin - 1) + 1 := by omega
    rw [hEq, bmPow_succ, bmMul_apply] at hxv
    obtain ⟨a, hxa, hDav⟩ := hxv
    have haV : a ∉ V := fun ha => Nat.find_min hex_to_V (by omega) ⟨a, ha, hxa⟩
    exact ⟨a, haV, hDav⟩
  obtain ⟨a, haV, hDav⟩ := hlast
  -- Since `v ∈ V`, `v = c i0` for some `i0 : Fin s`, so `v` has a predecessor `b ∈ V` and `bmPow D s v v = true`
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hvV
  have hpred : ∃ b ∈ V, D b v = true := by
    by_cases hi : i0.1 = 0
    · refine ⟨c (⟨s - 1, by omega⟩ : Fin s).castSucc,
        Finset.mem_image.mpr ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      have hs' := hstep ⟨s - 1, by omega⟩
      have h1 : (⟨s - 1, by omega⟩ : Fin s).succ = ⟨s, Nat.lt_succ_self s⟩ := by
        ext; simp [Fin.succ]; omega
      rw [h1, hcs] at hs'
      have h2 : c i0.castSucc = v0 := by
        have : i0.castSucc = 0 := by ext; exact hi
        rw [this, hc0]
      rw [← hi0, h2]; exact hs'
    · refine ⟨c (⟨i0.1 - 1, by omega⟩ : Fin s).castSucc,
        Finset.mem_image.mpr ⟨⟨i0.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      have hs' := hstep ⟨i0.1 - 1, by omega⟩
      have h1 : (⟨i0.1 - 1, by omega⟩ : Fin s).succ = i0.castSucc := by
        ext; simp [Fin.succ]; omega
      rw [h1, hi0] at hs'
      exact hs'
  obtain ⟨b, hbV, hDbv⟩ := hpred
  have hab : a ≠ b := fun h => haV (h ▸ hbV)
  -- Also `bmPow D s v v = true` (cyclic shift of the closed walk `c`)
  have hvv : bmPow D s v v = true := by
    rw [bmPow_iff_exists_walk]
    refine ⟨fun t => c (⟨(i0.1 + t.1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s).castSucc, ?_, ?_, ?_⟩
    · simp only [Fin.val_zero, add_zero]
      have : (⟨i0.1 % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = i0 := by
        ext; exact Nat.mod_eq_of_lt i0.2
      rw [this, hi0]
    · simp only [Nat.add_mod_right]
      have : (⟨i0.1 % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = i0 := by
        ext; exact Nat.mod_eq_of_lt i0.2
      rw [this, hi0]
    · intro t
      set idx := (i0.1 + t.1) % s
      have hidx : idx < s := Nat.mod_lt _ (by omega)
      have hs' := hstep ⟨idx, hidx⟩
      have hnext : c (⟨idx, hidx⟩ : Fin s).succ =
          c (⟨(i0.1 + (t.1 + 1)) % s, Nat.mod_lt _ (by omega)⟩ : Fin s).castSucc := by
        by_cases h1 : idx + 1 < s
        · have hmod : (i0.1 + (t.1 + 1)) % s = idx + 1 := by
            have : i0.1 + (t.1 + 1) = (i0.1 + t.1) + 1 := by omega
            rw [this, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < s)]
            exact Nat.mod_eq_of_lt h1
          congr 1; ext; simp [Fin.succ, hmod]
        · have h1' : idx + 1 = s := by omega
          have hmod : (i0.1 + (t.1 + 1)) % s = 0 := by
            have : i0.1 + (t.1 + 1) = (i0.1 + t.1) + 1 := by omega
            rw [this, Nat.add_mod]
            show (idx + 1 % s) % s = 0
            by_cases hs1' : s = 1
            · subst hs1'; exact Nat.mod_one _
            · rw [Nat.mod_eq_of_lt (by omega : 1 < s), h1', Nat.mod_self]
          have hEq1 : (⟨idx, hidx⟩ : Fin s).succ = ⟨s, Nat.lt_succ_self s⟩ := by
            ext; simp [Fin.succ, h1']
          have hEq2 : (⟨(i0.1 + (t.1 + 1)) % s, Nat.mod_lt _ (by omega)⟩ : Fin s).castSucc = 0 := by
            ext; simp [hmod]
          rw [hEq1, hcs, hEq2, hc0]
      change D (c (⟨idx, hidx⟩ : Fin s).castSucc)
        (c (⟨(i0.1 + (t.1 + 1)) % s, Nat.mod_lt _ (by omega)⟩ : Fin s).castSucc) = true
      rw [← hnext]
      exact hs'
  -- Define `N j := {u | bmPow D (1 + j * s) u v = true}`
  let N : ℕ → Finset (Fin n) := fun j =>
    Finset.univ.filter fun u => bmPow D (1 + j * s) u v = true
  have hN0_card : 2 ≤ (N 0).card := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ N 0 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, add_zero, bmPow_one]
      rcases hu with rfl | rfl <;> assumption
    calc 2 = ({a, b} : Finset (Fin n)).card := (Finset.card_pair hab).symm
      _ ≤ (N 0).card := Finset.card_le_card hsub
  have hN_mono : ∀ j, N j ⊆ N (j + 1) := by
    intro j u hu
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hEq : 1 + (j + 1) * s = (1 + j * s) + s := by ring
    rw [hEq, bmPow_add, bmMul_apply]
    exact ⟨v, hu, hvv⟩
  have hN_step : ∀ j u, u ∈ N (j + 1) ↔ ∃ z ∈ N j, bmPow D s u z = true := by
    intro j u
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    have hEq : 1 + (j + 1) * s = s + (1 + j * s) := by ring
    rw [hEq, bmPow_add, bmMul_apply]
    tauto
  -- If `N j = N (j + 1)`, then `N (j + r) = N j` for all `r`, forcing `N j = univ`
  have hN_stall : ∀ j, N j = N (j + 1) → N j = Finset.univ := by
    intro j hEq
    have hall : ∀ r, N (j + r) = N j := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        ext u
        rw [show j + (r + 1) = (j + r) + 1 by omega, hN_step, ih, ← hN_step, ← hEq]
    -- Choose `r` large enough that `1 + (j + r) * s ≥ T`
    have hbig : N (j + T) = Finset.univ := by
      ext u
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hT (1 + (j + T) * s) (by nlinarith) u v
    rw [← hall T, hbig]
  -- By induction on `j`, either `N j = univ` or `j + 2 ≤ (N j).card`
  have hgrow : ∀ j, N j = Finset.univ ∨ j + 2 ≤ (N j).card := by
    intro j
    induction j with
    | zero => right; simpa using hN0_card
    | succ j ih =>
      rcases ih with huniv | hcard
      · left
        exact Finset.eq_univ_iff_forall.mpr fun u => hN_mono j (huniv ▸ Finset.mem_univ u)
      · by_cases hEq : N j = N (j + 1)
        · left; rw [← hEq]; exact hN_stall j hEq
        · right
          have hss : N j ⊂ N (j + 1) := ssubset_iff_subset_ne.mpr ⟨hN_mono j, hEq⟩
          have hlt := Finset.card_lt_card hss
          omega
  -- At `j = n - 2`, `N (n - 2)` must be `Finset.univ`
  have hfinal : N (n - 2) = Finset.univ := by
    rcases hgrow (n - 2) with huniv | hcard
    · exact huniv
    · apply Finset.eq_univ_of_card
      have hle : (N (n - 2)).card ≤ n := by simpa using Finset.card_le_univ (N (n - 2))
      simp; omega
  refine ⟨1 + (n - 2) * s, by omega, by nlinarith, v, fun u => ?_⟩
  have hu : u ∈ N (n - 2) := hfinal ▸ Finset.mem_univ u
  simpa [N] using hu

/-- The Schwarz positive-column bound `n^2 - 3n + 3 = (n - 1)(n - 2) + 1` (exact in `ℕ` for `n ≥ 2`). -/
def schwarzBound (n : ℕ) : ℕ := (n - 1) * (n - 2) + 1

lemma schwarzBound_eq_add_sub {n : ℕ} (hn : 2 ≤ n) :
    schwarzBound n = n ^ 2 + 3 - 3 * n := by
  unfold schwarzBound
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 * n ≤ n ^ 2 + 3 by nlinarith]
  ring

lemma schwarzBound_eq_sub_add {n : ℕ} (hn : 3 ≤ n) :
    schwarzBound n = n ^ 2 - 3 * n + 3 := by
  unfold schwarzBound
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 * n ≤ n ^ 2 by nlinarith]
  ring

lemma add_schwarzBound_eq_sq {n : ℕ} (hn : 2 ≤ n) :
    (n - 2) + schwarzBound n = (n - 1) ^ 2 := by
  unfold schwarzBound
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
  ring

/-- **Lemma 1(1), irreducible case.** -/
theorem posColExp_le_of_sc {n : ℕ} (hn : 2 ≤ n) {D : BoolMat n}
    (hsc : IsStronglyConnected D) (hD : HasNoZeroRow D)
    (hpos : ∃ k ≥ 1, HasPosCol (bmPow D k)) :
    ∃ k, 1 ≤ k ∧ k ≤ schwarzBound n ∧ HasPosCol (bmPow D k) := by
  obtain ⟨k0, hk0_pos, hk0⟩ := hpos
  have hprim := primitive_of_sc_posCol hsc hD hk0
  obtain ⟨s, hs1, hsn, hcy⟩ := exists_short_cycle_of_primitive hn hsc hprim
  obtain ⟨k, hk1, hkle, hkpos⟩ := posColExp_le_of_cycle hn hsc hD ⟨k0, hk0_pos, hk0⟩ hs1 hsn hcy
  refine ⟨k, hk1, ?_, hkpos⟩
  unfold schwarzBound
  have h1 : s * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right (n - 2) hsn
  omega

/-- **Lemma 1(1) & (2), reducible case:** if `D` is reducible (`¬ IsStronglyConnected D`),
    then `w_1(D) ≤ schwarzBound n`, and strictly `< schwarzBound n` for `n ≥ 3`. -/
theorem posColExp_reducible {n : ℕ} (hn : 2 ≤ n) {D : BoolMat n}
    (hred : ¬ IsStronglyConnected D) (hD : HasNoZeroRow D)
    (hpos : ∃ k ≥ 1, HasPosCol (bmPow D k)) :
    ∃ k, 1 ≤ k ∧ (if 3 ≤ n then k < schwarzBound n else k ≤ schwarzBound n) ∧ HasPosCol (bmPow D k) := by
  classical
  obtain ⟨k0, hk0_pos, v0, hv0⟩ := hpos
  -- Every vertex reaches `v0`
  have hall_to_v0 : ∀ u, Reachable D u v0 := fun u => ⟨k0, hv0 u⟩
  -- Define `S0 := {w | Reachable D v0 w}`
  let S0 : Finset (Fin n) := Finset.univ.filter fun w => Reachable D v0 w
  have hv0_mem : v0 ∈ S0 := by
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, by simp [bmPow_zero, bmId_apply]⟩
  -- `S0` is closed under outgoing edges of `D`
  have hS0_closed : ∀ u ∈ S0, ∀ w, D u w = true → w ∈ S0 := by
    intro u hu w hDuw
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨d, hd⟩ := hu
    exact ⟨d + 1, (bmMul_apply _ _ _ _).mpr ⟨u, hd, hDuw⟩⟩
  -- `S0 ≠ univ` (otherwise `D` would be strongly connected)
  have hS0_ne_univ : S0 ≠ Finset.univ := by
    intro hEq
    apply hred
    intro u w
    obtain ⟨d1, hd1⟩ := hall_to_v0 u
    have hw : w ∈ S0 := hEq ▸ Finset.mem_univ w
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨d2, hd2⟩ := hw
    exact ⟨d1 + d2, by rw [bmPow_add, bmMul_apply]; exact ⟨v0, hd1, hd2⟩⟩
  set m := S0.card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨v0, hv0_mem⟩
  have hmn : m ≤ n - 1 := by
    have hlt : S0.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hS0_ne_univ⟩)
    simp at hlt; omega
  -- Every vertex `u` reaches `S0` in at most `n - m` steps
  have hreach_S0 : ∀ u : Fin n, ∃ d ≤ n - m, ∃ w ∈ S0, bmPow D d u w = true := by
    intro u
    have hex : ∃ d, ∃ w ∈ S0, bmPow D d u w = true := ⟨k0, v0, hv0_mem, hv0 u⟩
    let d := Nat.find hex
    obtain ⟨w, hw, hdw⟩ := Nat.find_spec hex
    refine ⟨d, ?_, w, hw, hdw⟩
    by_contra hgt
    obtain ⟨c, h0, h1, hstep⟩ := (bmPow_iff_exists_walk D d u w).mp hdw
    -- Vertices `c 0, ..., c (d - 1)` all lie outside `S0` (by minimality of `d`)
    have hout : ∀ i : Fin d, c i.castSucc ∉ S0 := by
      intro i hi
      have hwalk : bmPow D i.1 u (c i.castSucc) = true := by
        rw [bmPow_iff_exists_walk]
        exact ⟨fun t => c ⟨t.1, by omega⟩, h0, rfl, fun t => hstep ⟨t.1, by omega⟩⟩
      exact Nat.find_min hex i.2 ⟨c i.castSucc, hi, hwalk⟩
    -- Since `d > n - m = |(univ \ S0)|`, two of `c 0, ..., c (d-1)` must coincide
    have hcard_compl : (Finset.univ \ S0).card = n - m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [m]
    have hmaps : ∀ i : Fin d, c i.castSucc ∈ Finset.univ \ S0 := fun i =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout i⟩
    have hnotinj : ¬ Function.Injective (fun i : Fin d => c i.castSucc) := by
      intro hinj
      have := Finset.card_le_card_of_injOn (fun i : Fin d => c i.castSucc)
        (s := Finset.univ) (t := Finset.univ \ S0) (fun i _ => hmaps i) hinj.injOn
      simp [hcard_compl] at this
      omega
    unfold Function.Injective at hnotinj
    push_neg at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm hne.symm (by omega)
    set d' := d - (j.1 - i.1)
    have hd'_lt : d' < d := by omega
    have hwalk' : bmPow D d' u w = true := by
      rw [bmPow_iff_exists_walk]
      let c' : Fin (d' + 1) → Fin n := fun t =>
        if ht : t.1 ≤ i.1 then c ⟨t.1, by omega⟩
        else c ⟨t.1 + (j.1 - i.1), by omega⟩
      refine ⟨c', ?_, ?_, ?_⟩
      · simp [c', h0]
      · simp only [c']
        have hnotle : ¬ (d' ≤ i.1) := by omega
        rw [dif_neg hnotle]
        have hEq : (⟨d' + (j.1 - i.1), by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := by
          ext; simp [d']; omega
        rw [hEq, h1]
      · intro t
        simp only [c', Fin.val_castSucc, Fin.val_succ]
        by_cases ht1 : t.1 + 1 ≤ i.1
        · have ht0 : t.1 ≤ i.1 := by omega
          rw [dif_pos ht0, dif_pos ht1]
          exact hstep ⟨t.1, by omega⟩
        · by_cases ht0 : t.1 ≤ i.1
          · have hti : t.1 = i.1 := by omega
            rw [dif_pos ht0, dif_neg ht1]
            have hEq1 : (⟨t.1, by omega⟩ : Fin (d + 1)) = i.castSucc := by ext; exact hti
            have hEq2 : (⟨t.1 + 1 + (j.1 - i.1), by omega⟩ : Fin (d + 1)) = j.succ := by
              ext; simp [Fin.succ]; omega
            rw [hEq1, hij, hEq2]
            exact hstep j
          · rw [dif_neg ht0, dif_neg ht1]
            have hEq2 : (⟨t.1 + 1 + (j.1 - i.1), by omega⟩ : Fin (d + 1)) =
                (⟨t.1 + (j.1 - i.1), by omega⟩ : Fin d).succ := by
              ext; simp [Fin.succ]; omega
            rw [hEq2]
            exact hstep ⟨t.1 + (j.1 - i.1), by omega⟩
    exact Nat.find_min hex hd'_lt ⟨w, hw, hwalk'⟩
  -- Case split: `m = 1` vs `m ≥ 2`
  by_cases hm_eq1 : m = 1
  · -- `S0 = {v0}` with self-loop `D v0 v0 = true`
    have hS0_eq : S0 = {v0} := Finset.card_eq_one.mp hm_eq1 |> fun ⟨a, ha⟩ => by
      have : v0 ∈ ({a} : Finset (Fin n)) := ha ▸ hv0_mem
      rw [Finset.mem_singleton] at this; subst a; exact ha
    have hloop : D v0 v0 = true := by
      obtain ⟨w, hw⟩ := hD v0
      have hwS0 : w ∈ S0 := hS0_closed v0 hv0_mem w hw
      rw [hS0_eq, Finset.mem_singleton] at hwS0
      rwa [hwS0] at hw
    have hloop_pow : ∀ r, bmPow D r v0 v0 = true := by
      intro r
      induction r with
      | zero => simp [bmPow_zero, bmId_apply]
      | succ r ih => rw [bmPow_succ, bmMul_apply]; exact ⟨v0, ih, hloop⟩
    refine ⟨n - 1, by omega, ?_, v0, fun u => ?_⟩
    · split_ifs with hn3
      · unfold schwarzBound
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
        nlinarith
      · unfold schwarzBound
        have : n = 2 := by omega
        subst this; norm_num
    · obtain ⟨d, hd, w, hw, hdw⟩ := hreach_S0 u
      rw [hS0_eq, Finset.mem_singleton] at hw; subst w
      have hEq : n - 1 = d + (n - 1 - d) := by omega
      rw [hEq, bmPow_add, bmMul_apply]
      exact ⟨v0, hdw, hloop_pow _⟩
  · -- `2 ≤ m ≤ n - 1`: restrict `D` to `S0` via `e : S0 ≃ Fin m`
    have hm2 : 2 ≤ m := by omega
    let e : {x : Fin n // x ∈ S0} ≃ Fin m := S0.equivFin
    let D0 : BoolMat m := fun i j => D (e.symm i).1 (e.symm j).1
    -- Powers of `D0` match powers of `D` on `S0` (since `S0` is closed)
    have hpow_D0 : ∀ (t : ℕ) (i j : Fin m),
        bmPow D0 t i j = bmPow D t (e.symm i).1 (e.symm j).1 := by
      intro t
      induction t with
      | zero =>
        intro i j
        apply Bool.eq_iff_iff.mpr
        simp only [bmPow_zero, bmId_apply]
        constructor
        · rintro rfl; rfl
        · intro h; exact e.symm.injective (Subtype.ext h)
      | succ t ih =>
        intro i j
        apply Bool.eq_iff_iff.mpr
        simp only [bmPow_succ, bmMul_apply]
        constructor
        · rintro ⟨l, hl1, hl2⟩
          rw [ih] at hl1
          exact ⟨(e.symm l).1, hl1, hl2⟩
        · rintro ⟨w, hw1, hw2⟩
          -- Since `(e.symm i).1 ∈ S0`, every vertex reachable from it is in `S0`
          have hwS0 : w ∈ S0 := by
            have hstep_cl : ∀ (r : ℕ) (a b : Fin n), a ∈ S0 → bmPow D r a b = true → b ∈ S0 := by
              intro r
              induction r with
              | zero => intro a b ha hab; rw [bmPow_zero, bmId_apply] at hab; exact hab ▸ ha
              | succ r ihr =>
                intro a b ha hab
                rw [bmPow_succ, bmMul_apply] at hab
                obtain ⟨c, hac, hcb⟩ := hab
                exact hS0_closed c (ihr a c ha hac) b hcb
            exact hstep_cl t (e.symm i).1 w (e.symm i).2 hw1
          refine ⟨e ⟨w, hwS0⟩, ?_, ?_⟩
          · rw [ih, Equiv.symm_apply_apply]; exact hw1
          · simp [D0, hw2]
    have hD0_nz : HasNoZeroRow D0 := by
      intro i
      obtain ⟨w, hw⟩ := hD (e.symm i).1
      have hwS0 := hS0_closed _ (e.symm i).2 w hw
      exact ⟨e ⟨w, hwS0⟩, by simp [D0, hw]⟩
    have hD0_sc : IsStronglyConnected D0 := by
      intro i j
      obtain ⟨d1, hd1⟩ := hall_to_v0 (e.symm i).1
      have hjS0 := (e.symm j).2
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hjS0
      obtain ⟨d2, hd2⟩ := hjS0
      refine ⟨d1 + d2, ?_⟩
      rw [hpow_D0, bmPow_add, bmMul_apply]
      exact ⟨v0, hd1, hd2⟩
    have hD0_pos : ∃ k ≥ 1, HasPosCol (bmPow D0 k) := by
      refine ⟨k0, hk0_pos, e ⟨v0, hv0_mem⟩, fun i => ?_⟩
      rw [hpow_D0, Equiv.symm_apply_apply]
      exact hv0 _
    obtain ⟨k1, hk1_pos, hk1_le, v', hv'⟩ := posColExp_le_of_sc hm2 hD0_sc hD0_nz hD0_pos
    refine ⟨n - m + k1, by omega, ?_, (e.symm v').1, fun u => ?_⟩
    · split_ifs with hn3
      · unfold schwarzBound at hk1_le ⊢
        have hlt : n - m + ((m - 1) * (m - 2) + 1) < (n - 1) * (n - 2) + 1 := by
          have hmZ : (2 : ℤ) ≤ m := by omega
          have hmnZ : (m : ℤ) ≤ n - 1 := by omega
          zify [show m ≤ n by omega, show 1 ≤ m by omega, show 2 ≤ m by omega,
            show 1 ≤ n by omega, show 2 ≤ n by omega]
          nlinarith
        omega
      · omega
    · obtain ⟨d, hd, w, hw, hdw⟩ := hreach_S0 u
      have hrem : k1 ≤ (n - m - d) + k1 := by omega
      have h2 : bmPow D0 ((n - m - d) + k1) (e ⟨w, hw⟩) v' = true :=
        posCol_mono hD0_nz hv' hrem (e ⟨w, hw⟩)
      rw [hpow_D0, Equiv.symm_apply_apply] at h2
      have hEq : n - m + k1 = d + ((n - m - d) + k1) := by omega
      rw [hEq, bmPow_add, bmMul_apply]
      exact ⟨w, hdw, h2⟩

/-- **Lemma 1(1) (Schwarz 1986):** for `n ≥ 2`, `HasNoZeroRow D` and `w_1(D) < ∞` imply
    `w_1(D) ≤ n^2 - 3n + 3 = schwarzBound n`. -/
theorem posColExp_le {n : ℕ} (hn : 2 ≤ n) {D : BoolMat n}
    (hD : HasNoZeroRow D) (hpos : ∃ k ≥ 1, HasPosCol (bmPow D k)) :
    ∃ k, 1 ≤ k ∧ k ≤ schwarzBound n ∧ HasPosCol (bmPow D k) := by
  by_cases hsc : IsStronglyConnected D
  · exact posColExp_le_of_sc hn hsc hD hpos
  · obtain ⟨k, hk1, hkb, hkpos⟩ := posColExp_reducible hn hsc hD hpos
    refine ⟨k, hk1, ?_, hkpos⟩
    split_ifs at hkb with hn3
    · exact le_of_lt hkb
    · exact hkb

/-- **Lemma 1(2):** if `n ≥ 3` and `D` is reducible, then `w_1(D) < n^2 - 3n + 3`. -/
theorem posColExp_lt_of_reducible {n : ℕ} (hn : 3 ≤ n) {D : BoolMat n}
    (hred : ¬ IsStronglyConnected D) (hD : HasNoZeroRow D)
    (hpos : ∃ k ≥ 1, HasPosCol (bmPow D k)) :
    ∃ k, 1 ≤ k ∧ k < schwarzBound n ∧ HasPosCol (bmPow D k) := by
  obtain ⟨k, hk1, hkb, hkpos⟩ := posColExp_reducible (by omega) hred hD hpos
  rw [if_pos hn] at hkb
  exact ⟨k, hk1, hkb, hkpos⟩

/-- **Lemma 1(3), strictness:** if `n ≥ 3`, `D` is strongly connected, and `D` has a cycle of
    length `1 ≤ s ≤ n - 2`, then `w_1(D) < n^2 - 3n + 3`. -/
theorem posColExp_lt_of_short_cycle {n : ℕ} (hn : 3 ≤ n) {D : BoolMat n}
    (hsc : IsStronglyConnected D) (hD : HasNoZeroRow D)
    (hpos : ∃ k ≥ 1, HasPosCol (bmPow D k))
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n - 2) (hcy : ∃ v0, bmPow D s v0 v0 = true) :
    ∃ k, 1 ≤ k ∧ k < schwarzBound n ∧ HasPosCol (bmPow D k) := by
  obtain ⟨k, hk1, hkle, hkpos⟩ := posColExp_le_of_cycle (by omega) hsc hD hpos hs1 (by omega) hcy
  refine ⟨k, hk1, ?_, hkpos⟩
  unfold schwarzBound
  have h1 : 1 + s * (n - 2) ≤ 1 + (n - 2) * (n - 2) := by
    have := Nat.mul_le_mul_right (n - 2) hsn; omega
  have h2 : 1 + (n - 2) * (n - 2) < (n - 1) * (n - 2) + 1 := by
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
    nlinarith
  omega

end InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.BoolMat
