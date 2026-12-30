import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.BallSize
import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.TernaryColoring

/-!
# Four-Row Binary Exact-`b` Burst-Deletion Code

Formalizes Theorem 2 (`thm:four-row`):
- For `b ≥ 1`, `2b < n ≤ 4b`, `m = min b (n - 2b)`, `g = if n < 4b then 2 else 3`:
  - `fourRow_code_correct`: every color class of admissible words under `chi (m - 1) ∘ lambda`
    corrects a burst of exactly `b` deletions.
  - `fourRow_size_bound`: existence of an exact-`b` code of size `≥ 2^{n-b-g}` (`m = 1`) and
    `≥ 2^{n-b-g} / (3(5m + 4))` (`m ≥ 2`), hence `B_b(n) ≥ 2^{n-b-g} / (3(5m + 4))`.
  - `fourRow_redundancy_bracket`: for all `b ≥ 1` and `b ≤ n ≤ 4b`,
    `b + log₂(1 + max(0, n - 2b)) - 1 ≤ r_b^{exact}(n) ≤ b + log₂(1 + max(0, n - 2b)) + log₂ 72`.
-/

namespace InfoTheory.PaperProofs.BurstDeletionExactRedundancy

open scoped BigOperators Classical

section FourRowDefs

/-- Number of columns of height `≥ 3`: `m = min b (n - 2b)`. -/
def fourRowM (b n : ℕ) : ℕ := min b (n - 2 * b)

/-- Guard overhead parameter `g = 2` if `n < 4b`, else `3`. -/
def fourRowG (b n : ℕ) : ℕ := if n < 4 * b then 2 else 3

/-- Sum of bits in column `c` modulo 2. -/
def colParity (b n : ℕ) (x : Word 2 n) (c : ℕ) : ℕ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val % b = c), (x i).val) % 2

/-- Guard column condition: column `m - 1` equals `010` (if `n < 4b`) or `0101` (if `n = 4b`). -/
def HasGuardCol (b n : ℕ) (x : Word 2 n) : Prop :=
  let m := fourRowM b n
  ∀ (t : ℕ) (ht : m - 1 + t * b < n), (x ⟨m - 1 + t * b, ht⟩).val = t % 2

/-- A binary word `x : Word 2 n` is admissible if column `m - 1` is the alternating guard
    column and every other column `c < b` (`c ≠ m - 1`) has even parity. -/
def IsAdmissible (b n : ℕ) (x : Word 2 n) : Prop :=
  HasGuardCol b n x ∧ ∀ c < b, c ≠ fourRowM b n - 1 → colParity b n x c = 0

/-- Whether column `c < m - 1` is nonconstant. -/
def isNonconstCol (b n : ℕ) (x : Word 2 n) (c : ℕ) : Bool :=
  if h2 : c + 2 * b < n then
    if h3 : c + 3 * b < n then
      decide (¬ (x ⟨c, by omega⟩ = x ⟨c + b, by omega⟩ ∧
                 x ⟨c, by omega⟩ = x ⟨c + 2 * b, h2⟩ ∧
                 x ⟨c, by omega⟩ = x ⟨c + 3 * b, h3⟩))
    else
      decide (¬ (x ⟨c, by omega⟩ = x ⟨c + b, by omega⟩ ∧
                 x ⟨c, by omega⟩ = x ⟨c + 2 * b, h2⟩))
  else false

/-- Ternary label of a nonconstant even-parity column `c < m - 1` of height 3 or 4. -/
def colLabel (b n : ℕ) (x : Word 2 n) (c : ℕ) : Fin 3 :=
  if h2 : c + 2 * b < n then
    if h3 : c + 3 * b < n then
      if x ⟨c, by omega⟩ = x ⟨c + 3 * b, h3⟩ then 0
      else if x ⟨c + b, by omega⟩ = x ⟨c + 3 * b, h3⟩ then 1
      else 2
    else
      if x ⟨c, by omega⟩ = 0 then 0
      else if x ⟨c + b, by omega⟩ = 0 then 1
      else 2
  else 0

/-- List of nonconstant column indices in `{0, ..., m - 2}`. -/
def nonconstCols (b n : ℕ) (x : Word 2 n) : List ℕ :=
  (List.range (fourRowM b n - 1)).filter (isNonconstCol b n x)

/-- Ternary word `λ(x)` as a list of labels of nonconstant columns in `{0, ..., m - 2}`. -/
def lambdaList (b n : ℕ) (x : Word 2 n) : List (Fin 3) :=
  (nonconstCols b n x).map (colLabel b n x)

/-- Color of an admissible word `x` under `χ_{m-1}(λ(x))`. -/
def fourRowColor (b n : ℕ) (x : Word 2 n) : ZMod 3 × ZMod (5 * (fourRowM b n - 1) + 9) :=
  let L := lambdaList b n x
  chi (fourRowM b n - 1) (fun i : Fin L.length => L[i.val])

end FourRowDefs

section RowSwapAction

/-- Height-3 even-parity column label action under swapping rows `(0, 1)` or `(1, 2)`. -/
lemma height3_swap01 (a0 a1 a2 : Fin 2) (hpar : (a0.val + a1.val + a2.val) % 2 = 0)
    (hnc : ¬ (a0 = a1 ∧ a0 = a2)) :
    (¬ (a1 = a0 ∧ a1 = a2)) ∧
    (let lbl : Fin 2 → Fin 2 → Fin 2 → Fin 3 := fun x0 x1 _ =>
       if x0 = 0 then 0 else if x1 = 0 then 1 else 2
     lbl a1 a0 a2 = swapOther 2 (lbl a0 a1 a2) ∧
     (a1 ≠ a0 ↔ lbl a1 a0 a2 ≠ lbl a0 a1 a2)) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp_all [swapOther]

lemma height3_swap12 (a0 a1 a2 : Fin 2) (hpar : (a0.val + a1.val + a2.val) % 2 = 0)
    (hnc : ¬ (a0 = a1 ∧ a0 = a2)) :
    (¬ (a0 = a2 ∧ a0 = a1)) ∧
    (let lbl : Fin 2 → Fin 2 → Fin 2 → Fin 3 := fun x0 x1 _ =>
       if x0 = 0 then 0 else if x1 = 0 then 1 else 2
     lbl a0 a2 a1 = swapOther 0 (lbl a0 a1 a2) ∧
     (a2 ≠ a1 ↔ lbl a0 a2 a1 ≠ lbl a0 a1 a2)) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp_all [swapOther]

/-- Height-4 even-parity column label action under swapping rows `(0, 1)`, `(1, 2)`, or `(2, 3)`. -/
lemma height4_swap01 (a0 a1 a2 a3 : Fin 2)
    (hpar : (a0.val + a1.val + a2.val + a3.val) % 2 = 0)
    (hnc : ¬ (a0 = a1 ∧ a0 = a2 ∧ a0 = a3)) :
    (¬ (a1 = a0 ∧ a1 = a2 ∧ a1 = a3)) ∧
    (let lbl : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 3 := fun x0 x1 _ x3 =>
       if x0 = x3 then 0 else if x1 = x3 then 1 else 2
     lbl a1 a0 a2 a3 = swapOther 2 (lbl a0 a1 a2 a3) ∧
     (a1 ≠ a0 ↔ lbl a1 a0 a2 a3 ≠ lbl a0 a1 a2 a3)) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> simp_all [swapOther]

lemma height4_swap12 (a0 a1 a2 a3 : Fin 2)
    (hpar : (a0.val + a1.val + a2.val + a3.val) % 2 = 0)
    (hnc : ¬ (a0 = a1 ∧ a0 = a2 ∧ a0 = a3)) :
    (¬ (a0 = a2 ∧ a0 = a1 ∧ a0 = a3)) ∧
    (let lbl : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 3 := fun x0 x1 _ x3 =>
       if x0 = x3 then 0 else if x1 = x3 then 1 else 2
     lbl a0 a2 a1 a3 = swapOther 0 (lbl a0 a1 a2 a3) ∧
     (a2 ≠ a1 ↔ lbl a0 a2 a1 a3 ≠ lbl a0 a1 a2 a3)) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> simp_all [swapOther]

lemma height4_swap23 (a0 a1 a2 a3 : Fin 2)
    (hpar : (a0.val + a1.val + a2.val + a3.val) % 2 = 0)
    (hnc : ¬ (a0 = a1 ∧ a0 = a2 ∧ a0 = a3)) :
    (¬ (a0 = a1 ∧ a0 = a3 ∧ a0 = a2)) ∧
    (let lbl : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 3 := fun x0 x1 _ x3 =>
       if x0 = x3 then 0 else if x1 = x3 then 1 else 2
     lbl a0 a1 a3 a2 = swapOther 2 (lbl a0 a1 a2 a3) ∧
     (a3 ≠ a2 ↔ lbl a0 a1 a3 a2 ≠ lbl a0 a1 a2 a3)) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> simp_all [swapOther]

end RowSwapAction

section AdmissibleCount

/-- Explicit cardinality of admissible words: `2^{n - b - g}`. -/
lemma card_admissible {b n : ℕ} (hb : 1 ≤ b) (hlo : 2 * b < n) (hhi : n ≤ 4 * b) :
    (Finset.univ.filter (fun x : Word 2 n => IsAdmissible b n x)).card =
      2 ^ (n - b - fourRowG b n) := by
  let m := fourRowM b n
  let g := fourRowG b n
  have hm1 : 1 ≤ m := by simp [m, fourRowM]; omega
  have hmb : m ≤ b := Nat.min_le_left _ _
  -- Partition `Fin n` into guard column, top non-guard row, and free positions
  let GPos : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val % b = m - 1)
  let TopPos : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < b ∧ i.val ≠ m - 1)
  let FreePos : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => b ≤ i.val ∧ i.val % b ≠ m - 1)
  have hG_card : GPos.card = g + 1 := by
    have hbij : GPos = (Finset.range (g + 1)).attach.image
        (fun t => (⟨m - 1 + t.val * b, by
          let tv := t.val
          have ht : tv < g + 1 := Finset.mem_range.mp t.2
          dsimp [g, fourRowG] at ht
          dsimp [m, fourRowM]
          by_cases h4 : n < 4 * b
          · rw [if_pos h4] at ht
            have ht2 : tv ≤ 2 := by omega
            have hle : min b (n - 2 * b) ≤ n - 2 * b := Nat.min_le_right _ _
            have hmul : t.val * b ≤ 2 * b := Nat.mul_le_mul_right b ht2
            omega
          · rw [if_neg h4] at ht
            have ht3 : tv ≤ 3 := by omega
            have hmin : min b (n - 2 * b) = b := by omega
            have hmul : t.val * b ≤ 3 * b := Nat.mul_le_mul_right b ht3
            omega⟩ : Fin n)) := by
      ext i
      simp only [GPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hmod
        refine ⟨i.val / b, ?_, ?_⟩
        · dsimp [g, fourRowG, m, fourRowM]
          have hdiv := Nat.div_add_mod i.val b
          have hcomm : b * (i.val / b) = (i.val / b) * b := Nat.mul_comm _ _
          by_cases h4 : n < 4 * b
          · rw [if_pos h4]
            have : i.val / b < 3 := by
              by_contra hge; push_neg at hge
              have hmul : 3 * b ≤ (i.val / b) * b := Nat.mul_le_mul_right b hge
              have hmin : m - 1 = min b (n - 2 * b) - 1 := rfl
              by_cases h3 : n ≤ 3 * b
              · have := i.isLt; omega
              · have hmb' : m = b := by dsimp [m, fourRowM]; omega
                have := i.isLt; omega
            omega
          · rw [if_neg h4]
            have : i.val / b < 4 := by
              by_contra hge; push_neg at hge
              have hmul : 4 * b ≤ (i.val / b) * b := Nat.mul_le_mul_right b hge
              omega
            omega
        · ext; dsimp
          have hdiv := Nat.div_add_mod i.val b
          have hcomm : b * (i.val / b) = (i.val / b) * b := Nat.mul_comm _ _
          omega
      · rintro ⟨t, _, rfl⟩
        dsimp
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro ⟨t1, _⟩ ⟨t2, _⟩ h
      have hv : m - 1 + t1 * b = m - 1 + t2 * b := congr_arg Fin.val h
      have : t1 * b = t2 * b := by omega
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (by omega) this)
  have hTop_card : TopPos.card = b - 1 := by
    have hbij : TopPos = ((Finset.range b).erase (m - 1)).attach.image
        (fun c => (⟨c.val, by have := Finset.mem_range.mp (Finset.mem_of_mem_erase c.2); omega⟩ : Fin n)) := by
      ext i
      simp only [TopPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨i.val, ⟨h2, h1⟩, rfl⟩
      · rintro ⟨c, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
        Finset.card_range]
    · intro ⟨c1, _⟩ ⟨c2, _⟩ h; exact Subtype.ext (congr_arg Fin.val h)
  have hpart : GPos ∪ TopPos ∪ FreePos = Finset.univ := by
    ext i
    simp only [Finset.mem_union, GPos, TopPos, FreePos, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases h1 : i.val % b = m - 1
    · left; left; exact h1
    · by_cases h2 : i.val < b
      · left; right; exact ⟨h2, by rw [Nat.mod_eq_of_lt h2] at h1; exact h1⟩
      · right; exact ⟨by omega, h1⟩
  have hdisj1 : Disjoint GPos TopPos := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [GPos, TopPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [Nat.mod_eq_of_lt hi2.1] at hi1
    exact hi2.2 hi1
  have hdisj2 : Disjoint (GPos ∪ TopPos) FreePos := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2 h1),
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
  have hFree_card : FreePos.card = n - b - g := by
    have huniv : (GPos ∪ TopPos ∪ FreePos).card = n := by rw [hpart]; simp
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hG_card, hTop_card] at huniv
    omega
  -- Bijection `{ x : Word 2 n // IsAdmissible b n x } ≃ (FreePos → Fin 2)`
  let colTail (c : ℕ) : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n => b ≤ j.val ∧ j.val % b = c)
  have hcol_split : ∀ (c : ℕ) (hc : c < b),
      Finset.univ.filter (fun j : Fin n => j.val % b = c) =
      insert ⟨c, by omega⟩ (colTail c) := by
    intro c hc
    ext j
    simp only [colTail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hmod
      by_cases hj : j.val < b
      · left; ext; dsimp; rw [Nat.mod_eq_of_lt hj] at hmod; exact hmod
      · right; exact ⟨by omega, hmod⟩
    · rintro (rfl | ⟨_, hmod⟩)
      · exact Nat.mod_eq_of_lt hc
      · exact hmod
  have hc_not_tail : ∀ (c : ℕ) (hc : c < b), (⟨c, by omega⟩ : Fin n) ∉ colTail c := by
    intro c hc hmem
    simp only [colTail, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    omega
  let e : { x : Word 2 n // IsAdmissible b n x } ≃ (FreePos → Fin 2) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun f =>
        ⟨fun i =>
          if h1 : i.val % b = m - 1 then ⟨(i.val / b) % 2, Nat.mod_lt _ (by omega)⟩
          else if h2 : b ≤ i.val then f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
          else
            ⟨(∑ j ∈ (colTail i.val).attach,
                (f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp j.2).2.1,
                  by rw [(Finset.mem_filter.mp j.2).2.2, ← Nat.mod_eq_of_lt (by omega : i.val < b)]; exact h1⟩⟩).val) % 2,
              Nat.mod_lt _ (by omega)⟩,
         by
          refine ⟨?_, ?_⟩
          · intro t ht
            have hmod : (m - 1 + t * b) % b = m - 1 := by
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hdiv : (m - 1 + t * b) / b = t := by
              rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
            dsimp only
            rw [dif_pos hmod, hdiv]
          · intro c hc hcm
            unfold colParity
            rw [hcol_split c hc, Finset.sum_insert (hc_not_tail c hc)]
            have hmodc : c % b = c := Nat.mod_eq_of_lt hc
            have htop : (if h1 : c % b = m - 1 then (⟨(c / b) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)
              else if h2 : b ≤ c then f ⟨⟨c, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
              else ⟨(∑ j ∈ (colTail c).attach,
                (f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp j.2).2.1,
                  by rw [(Finset.mem_filter.mp j.2).2.2, ← hmodc]; exact h1⟩⟩).val) % 2,
                Nat.mod_lt _ (by omega)⟩).val =
              (∑ j ∈ (colTail c).attach,
                (f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp j.2).2.1,
                  by rw [(Finset.mem_filter.mp j.2).2.2]; exact hcm⟩⟩).val) % 2 := by
              rw [dif_neg (by rw [hmodc]; exact hcm), dif_neg (by omega)]
            have htail : ∑ j ∈ colTail c,
                ((if h1 : j.val % b = m - 1 then (⟨(j.val / b) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)
                  else if h2 : b ≤ j.val then f ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
                  else ⟨(∑ k ∈ (colTail j.val).attach,
                    (f ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (Finset.mem_filter.mp k.2).2.1,
                      by rw [(Finset.mem_filter.mp k.2).2.2, ← Nat.mod_eq_of_lt (by omega : j.val < b)]; exact h1⟩⟩).val) % 2,
                    Nat.mod_lt _ (by omega)⟩).val) =
              ∑ j ∈ (colTail c).attach,
                (f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp j.2).2.1,
                  by rw [(Finset.mem_filter.mp j.2).2.2]; exact hcm⟩⟩).val := by
              rw [← Finset.sum_attach (colTail c)]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj := (Finset.mem_filter.mp j.2).2
              have hne : j.1.val % b ≠ m - 1 := by rw [hj.2]; exact hcm
              rw [dif_neg hne, dif_pos hj.1]
            dsimp only
            rw [htop, htail]
            omega⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (funext fun i => by
        dsimp only
        by_cases h1 : i.val % b = m - 1
        · rw [dif_pos h1]
          ext; dsimp
          have hdiv := Nat.div_add_mod i.val b
          have hcomm : b * (i.val / b) = (i.val / b) * b := Nat.mul_comm _ _
          have hguard := hx.1 (i.val / b) (by omega)
          have hidx : (⟨m - 1 + i.val / b * b, by omega⟩ : Fin n) = i := by
            ext; dsimp; omega
          rw [hidx] at hguard
          exact hguard.symm
        · rw [dif_neg h1]
          by_cases h2 : b ≤ i.val
          · rw [dif_pos h2]
          · rw [dif_neg h2]
            have hic : i.val < b := by omega
            have hne : i.val ≠ m - 1 := by rwa [Nat.mod_eq_of_lt hic] at h1
            have hpar := hx.2 i.val hic hne
            unfold colParity at hpar
            rw [hcol_split i.val hic, Finset.sum_insert (hc_not_tail i.val hic)] at hpar
            have hidx : (⟨i.val, by omega⟩ : Fin n) = i := by ext; rfl
            rw [hidx] at hpar
            have hsum_eq : ∑ j ∈ (colTail i.val).attach, (x j.1).val =
                ∑ j ∈ colTail i.val, (x j).val :=
              Finset.sum_attach (colTail i.val) (fun j => (x j).val)
            ext; dsimp
            rw [hsum_eq]
            have hxi : (x i).val < 2 := (x i).isLt
            omega)
      right_inv := fun f => funext fun ⟨i, hi⟩ => by
        have h := (Finset.mem_filter.mp hi).2
        dsimp only
        rw [dif_neg h.2, dif_pos h.1] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, hFree_card]

end AdmissibleCount

section Correctness

/-- Deleting a `b`-burst at `p` from `x` changes column `c`'s parity by the single deleted bit
    in `[p, p + b)` with residue `c`. -/
lemma colParity_burstDelete {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (x : Word 2 n) (p : ℕ) (hp : p + b ≤ n) (c : ℕ) (hc : c < b)
    (k : ℕ) (hk1 : p ≤ k) (hk2 : k < p + b) (hkc : k % b = c) :
    (colParity b n x c + (x ⟨k, by omega⟩).val) % 2 =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n - b) => i.val % b = c),
        (burstDelete b x p hp i).val) % 2 := by
  let Sx := Finset.univ.filter (fun i : Fin n => i.val % b = c)
  let Sy := Finset.univ.filter (fun i : Fin (n - b) => i.val % b = c)
  have hk_mem : (⟨k, by omega⟩ : Fin n) ∈ Sx := by
    simp [Sx, hkc]
  -- Bijection between `Sy` and `Sx.erase ⟨k, _⟩` via `i ↦ if i < p then i else i + b`
  have hsum_eq : ∑ i ∈ Sy, (burstDelete b x p hp i).val =
      ∑ j ∈ Sx.erase ⟨k, by omega⟩, (x j).val := by
    refine Finset.sum_bij
      (fun (i : Fin (n - b)) _ =>
        if h : i.val < p then (⟨i.val, by omega⟩ : Fin n) else ⟨i.val + b, by omega⟩)
      ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Sx, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact ⟨by intro heq; have := congr_arg Fin.val heq; dsimp at this; omega, hi⟩
      · exact ⟨by intro heq; have := congr_arg Fin.val heq; dsimp at this; omega, by simp [Nat.add_mod_right, hi]⟩
    · intro i1 _ i2 _ heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; exact this)
      · exfalso; have := congr_arg Fin.val heq; dsimp at this; omega
      · exfalso; have := congr_arg Fin.val heq; dsimp at this; omega
      · exact Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega)
    · intro j hj
      simp only [Sx, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨hjk, hjmod⟩
      have hj_not_in : ¬ (p ≤ j.val ∧ j.val < p + b) := by
        rintro ⟨h1, h2⟩
        apply hjk
        ext; dsimp
        have hdiv_j := Nat.div_add_mod j.val b
        have hdiv_k := Nat.div_add_mod k b
        have hq_eq : j.val / b = k / b := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (j.val / b + 1) * b ≤ k / b * b := Nat.mul_le_mul_right b hlt
            nlinarith
          · have : (k / b + 1) * b ≤ j.val / b * b := Nat.mul_le_mul_right b hgt
            nlinarith
        rw [hq_eq] at hdiv_j
        omega
      by_cases hlt : j.val < p
      · refine ⟨⟨j.val, by omega⟩, by simp [Sy, hjmod], ?_⟩
        simp [hlt]
      · refine ⟨⟨j.val - b, by omega⟩, by
          simp only [Sy, Finset.mem_filter, Finset.mem_univ, true_and]
          have hge : p + b ≤ j.val := by omega
          have heq : j.val = (j.val - b) + b := by omega
          have hmod := congr_arg (· % b) heq
          rw [Nat.add_mod_right] at hmod
          exact hmod.symm.trans hjmod, ?_⟩
        simp only [show ¬ (j.val - b < p) by omega, ↓reduceDIte]
        ext; dsimp; omega
    · intro i _
      simp only [burstDelete]
      split_ifs <;> rfl
  rw [hsum_eq]
  unfold colParity
  have hadd := Finset.add_sum_erase Sx (fun j : Fin n => (x j).val) hk_mem
  have h2 : (∑ j ∈ Sx, (x j).val) = (x ⟨k, by omega⟩).val + ∑ j ∈ Sx.erase ⟨k, by omega⟩, (x j).val :=
    hadd.symm
  have hlt_xk := (x ⟨k, by omega⟩).isLt
  have hSx_eq : (∑ i with i.val % b = c, (x i).val) = ∑ j ∈ Sx, (x j).val := rfl
  rw [hSx_eq, h2]
  omega

lemma chi_congr {M m1 m2 : ℕ} (h : m1 = m2) (u1 : Fin m1 → Fin 3) (u2 : Fin m2 → Fin 3)
    (heq : ∀ i (hi : i < m1), u1 ⟨i, hi⟩ = u2 ⟨i, h ▸ hi⟩) :
    chi M u1 = chi M u2 := by
  subst h
  congr 1
  funext i
  exact heq i.val i.isLt

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (Correctness of every color class of the four-row code).**
    For `b ≥ 1`, `2b < n ≤ 4b`, any two distinct admissible words `x, z` sharing a
    common exact-`b` burst deletion satisfy `m ≥ 2` and `fourRowColor b n x ≠ fourRowColor b n z`. -/
theorem fourRow_code_correct {b n : ℕ} (hb : 1 ≤ b) (hlo : 2 * b < n) (hhi : n ≤ 4 * b)
    {x z : Word 2 n} (hx : IsAdmissible b n x) (hz : IsAdmissible b n z) (hxz : x ≠ z)
    (hshared : ¬ Disjoint (burstDelBall b x) (burstDelBall b z)) :
    2 ≤ fourRowM b n ∧ fourRowColor b n x ≠ fourRowColor b n z := by
  rw [Finset.not_disjoint_iff] at hshared
  rcases hshared with ⟨y, hyx, hyz⟩
  rw [mem_burstDelBall (by omega)] at hyx hyz
  rcases hyx with ⟨p, hp, hpx⟩
  rcases hyz with ⟨r, hr, hrz⟩
  -- WLOG `p ≤ r` by symmetry
  suffices hWLOG : ∀ {x1 z1 : Word 2 n} {p1 r1 : ℕ}
      (hx1 : IsAdmissible b n x1) (hz1 : IsAdmissible b n z1) (hxz1 : x1 ≠ z1)
      (hp1 : p1 + b ≤ n) (hr1 : r1 + b ≤ n) (hpr : p1 ≤ r1)
      (heq : burstDelete b x1 p1 hp1 = burstDelete b z1 r1 hr1),
      2 ≤ fourRowM b n ∧ fourRowColor b n x1 ≠ fourRowColor b n z1 by
    by_cases hpr : p ≤ r
    · exact hWLOG hx hz hxz hp hr hpr (hpx.trans hrz.symm)
    · have := hWLOG hz hx hxz.symm hr hp (by omega) (hrz.trans hpx.symm)
      exact ⟨this.1, this.2.symm⟩
  intro x1 z1 p1 r1 hx1 hz1 hxz1 hp1 hr1 hpr heq
  let m := fourRowM b n
  have hm1 : 1 ≤ m := by simp [m, fourRowM]; omega
  have hmb : m ≤ b := Nat.min_le_left _ _
  -- Step 1: No `s ∈ [p1, r1)` satisfies `s % b = m - 1` (by the alternating guard column!)
  have hno_guard : ∀ s, p1 ≤ s → s < r1 → s % b ≠ m - 1 := by
    intro s hs1 hs2 hmod
    -- Let `t = s / b`, so `s = m - 1 + t * b`, and `s < r1 ≤ n - b`, so `m - 1 + (t + 1) * b < n`.
    let t := s / b
    have hs_eq : s = m - 1 + t * b := by
      have hdiv := Nat.div_add_mod s b
      change b * t + s % b = s at hdiv
      have := Nat.mul_comm b t
      omega
    have hval := congr_fun heq ⟨s, by omega⟩
    simp only [burstDelete, show ¬ (s < p1) by omega, hs2, ↓reduceDIte] at hval
    have hx_val : (x1 ⟨s + b, by omega⟩).val = (t + 1) % 2 := by
      have hsb : m - 1 + (t + 1) * b = s + b := by rw [hs_eq]; ring
      have hguard := hx1.1 (t + 1) (by omega)
      have hidx : (⟨m - 1 + (t + 1) * b, by omega⟩ : Fin n) = ⟨s + b, by omega⟩ := by
        ext; dsimp; exact hsb
      rwa [hidx] at hguard
    have hz_val : (z1 ⟨s, by omega⟩).val = t % 2 := by
      have hguard := hz1.1 t (by omega)
      have hidx : (⟨m - 1 + t * b, by omega⟩ : Fin n) = ⟨s, by omega⟩ := by
        ext; dsimp; exact hs_eq.symm
      rwa [hidx] at hguard
    have hcongr := congr_arg Fin.val hval
    rw [hx_val, hz_val] at hcongr
    omega
  -- Step 2: Therefore `r1 - p1 < b`!
  have hrp_lt : r1 - p1 < b := by
    by_contra hge
    push_neg at hge
    -- Find `s ∈ [p1, p1 + b)` with `s % b = m - 1`
    let off := (m - 1 + b - p1 % b) % b
    let s := p1 + off
    have hs1 : p1 ≤ s := by omega
    have hs2 : s < r1 := by have : off < b := Nat.mod_lt _ (by omega); omega
    have hs_mod : s % b = m - 1 := by
      have hpmod : p1 % b < b := Nat.mod_lt _ (by omega)
      have hsum : p1 % b + (m - 1 + b - p1 % b) = m - 1 + b := by omega
      dsimp [s, off]
      rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod, hsum, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    exact hno_guard s hs1 hs2 hs_mod
  -- Step 3: For every column `c < b`, characterize `z1` vs `x1` on column `c`!
  -- First, for every `k < n`:
  --   if `k < p1`, `x1 k = z1 k`;
  --   if `k ≥ r1 + b`, `x1 k = z1 k`;
  --   if `p1 ≤ k < r1`, `z1 k = x1 (k + b)` (from `heq` at `k`);
  --   if `r1 ≤ k < p1 + b`: `k` is in BOTH `[p1, p1 + b)` and `[r1, r1 + b)`!
  --     So if `k % b ≠ m - 1`, `x1 k = z1 k` by `colParity_burstDelete`!
  --     And if `k % b = m - 1`, `x1 k = z1 k` by `HasGuardCol`!
  --   if `p1 + b ≤ k < r1 + b`: let `s = k - b ∈ [p1, r1)`. Then `s % b ≠ m - 1`, so
  --     by `colParity_burstDelete`, `z1 k = x1 s`!
  have hcol_guard_eq : ∀ (k : Fin n), k.val % b = m - 1 → x1 k = z1 k := by
    intro k hk
    have hdiv := Nat.div_add_mod k.val b
    have hmul := Nat.mul_comm b (k.val / b)
    have h1 := hx1.1 (k.val / b) (by omega)
    have h2 := hz1.1 (k.val / b) (by omega)
    have hidx : (⟨m - 1 + k.val / b * b, by omega⟩ : Fin n) = k := by ext; dsimp; omega
    rw [hidx] at h1 h2
    exact Fin.ext (h1.trans h2.symm)
  have hdel_bit_eq : ∀ (c : ℕ) (hc : c < b) (hcm : c ≠ m - 1)
      (kx kz : ℕ) (hkx1 : p1 ≤ kx) (hkx2 : kx < p1 + b) (hkxc : kx % b = c)
      (hkz1 : r1 ≤ kz) (hkz2 : kz < r1 + b) (hkzc : kz % b = c),
      x1 ⟨kx, by omega⟩ = z1 ⟨kz, by omega⟩ := by
    intro c hc hcm kx kz hkx1 hkx2 hkxc hkz1 hkz2 hkzc
    have hpx := colParity_burstDelete hb (by omega) x1 p1 hp1 c hc kx hkx1 hkx2 hkxc
    have hpz := colParity_burstDelete hb (by omega) z1 r1 hr1 c hc kz hkz1 hkz2 hkzc
    rw [hx1.2 c hc hcm, Nat.zero_add] at hpx
    rw [hz1.2 c hc hcm, Nat.zero_add] at hpz
    rw [heq] at hpx
    have hval : (x1 ⟨kx, by omega⟩).val % 2 = (z1 ⟨kz, by omega⟩).val % 2 := hpx.trans hpz.symm
    have hxlt := (x1 ⟨kx, by omega⟩).isLt
    have hzlt := (z1 ⟨kz, by omega⟩).isLt
    exact Fin.ext (by omega)
  have hpointwise : ∀ (k : Fin n),
      (k.val < p1 → z1 k = x1 k) ∧
      (r1 + b ≤ k.val → z1 k = x1 k) ∧
      (r1 ≤ k.val → k.val < p1 + b → z1 k = x1 k) ∧
      (p1 ≤ k.val → ∀ (_ : k.val < r1), z1 k = x1 ⟨k.val + b, by omega⟩) ∧
      (p1 + b ≤ k.val → k.val < r1 + b → z1 k = x1 ⟨k.val - b, by omega⟩) := by
    intro k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hlt
      have hv := congr_fun heq ⟨k.val, by omega⟩
      simp only [burstDelete, hlt, show k.val < r1 by omega, ↓reduceDIte] at hv
      exact hv.symm
    · intro hge
      have hv := congr_fun heq ⟨k.val - b, by omega⟩
      simp only [burstDelete, show ¬ (k.val - b < p1) by omega,
        show ¬ (k.val - b < r1) by omega, ↓reduceDIte] at hv
      have hidx : (⟨k.val - b + b, by omega⟩ : Fin n) = k := by ext; dsimp; omega
      rw [hidx] at hv
      exact hv.symm
    · intro h1 h2
      by_cases hcm : k.val % b = m - 1
      · exact (hcol_guard_eq k hcm).symm
      · exact (hdel_bit_eq (k.val % b) (Nat.mod_lt _ (by omega)) hcm
          k.val k.val (by omega) h2 rfl h1 (by omega) rfl).symm
    · intro h1 h2
      have hv := congr_fun heq ⟨k.val, by omega⟩
      simp only [burstDelete, show ¬ (k.val < p1) by omega, h2, ↓reduceDIte] at hv
      exact hv.symm
    · intro h1 h2
      have hcm : (k.val - b) % b ≠ m - 1 := hno_guard (k.val - b) (by omega) (by omega)
      have hmod_eq : k.val % b = (k.val - b) % b := by
        have : k.val = (k.val - b) + b := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right]
      exact (hdel_bit_eq ((k.val - b) % b) (Nat.mod_lt _ (by omega)) hcm
        (k.val - b) k.val (by omega) (by omega) rfl (by omega) h2 hmod_eq).symm
  -- Step 4: Every height-2 column (`c ≥ m`) is constant in `x1`, so `z1` agrees with `x1` on it!
  have hcol_ge_m_eq : ∀ (k : Fin n), m - 1 ≤ k.val % b → z1 k = x1 k := by
    intro k hk
    by_cases hguard : k.val % b = m - 1
    · exact (hcol_guard_eq k hguard).symm
    · -- `m ≤ k.val % b < b`, so `n < 3b` and `k.val % b + 2b ≥ n`, meaning column `c` has height 2!
      have hc_ge : m ≤ k.val % b := by omega
      have hc_lt : k.val % b < b := Nat.mod_lt _ (by omega)
      have hht2 : k.val % b + 2 * b ≥ n := by
        dsimp [m, fourRowM] at hc_ge; omega
      -- So `k.val < 2b`, and column `c = k.val % b` consists ONLY of `c` and `c + b`,
      -- whose sum mod 2 is 0 in `x1`, so `x1 c = x1 (c + b)`!
      let c := k.val % b
      have hcol_const : x1 ⟨c, by omega⟩ = x1 ⟨c + b, by omega⟩ := by
        have hpar := hx1.2 c hc_lt (by omega)
        unfold colParity at hpar
        have hfilt : Finset.univ.filter (fun j : Fin n => j.val % b = c) =
            {⟨c, by omega⟩, ⟨c + b, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hmod
            have hdiv := Nat.div_add_mod j.val b
            have hjlt := j.isLt
            dsimp [c] at hmod
            have hq : j.val / b < 2 := by
              by_contra hge
              have : b * 2 ≤ b * (j.val / b) := Nat.mul_le_mul_left b (by omega)
              omega
            interval_cases (j.val / b)
            · left; ext; dsimp; omega
            · right; ext; dsimp; omega
          · rintro (rfl | rfl)
            · exact Nat.mod_eq_of_lt hc_lt
            · dsimp [c]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hc_lt]
        rw [hfilt, Finset.sum_pair (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)] at hpar
        have h1 := (x1 ⟨c, by omega⟩).isLt
        have h2 := (x1 ⟨c + b, by omega⟩).isLt
        exact Fin.ext (by omega)
      -- Now check all 5 ranges of `k.val`!
      have hk_lt_2b : k.val < 2 * b := by
        have hdiv := Nat.div_add_mod k.val b
        have hklt := k.isLt
        have : k.val / b < 2 := by nlinarith
        nlinarith
      by_cases h1 : k.val < p1
      · exact (hpointwise k).1 h1
      · by_cases h2 : r1 + b ≤ k.val
        · exact (hpointwise k).2.1 h2
        · by_cases h3 : r1 ≤ k.val ∧ k.val < p1 + b
          · exact (hpointwise k).2.2.1 h3.1 h3.2
          · by_cases h4 : p1 ≤ k.val ∧ k.val < r1
            · rw [(hpointwise k).2.2.2.1 h4.1 h4.2]
              -- Here `k.val + b < n`, so `k.val = c` and `k.val + b = c + b`!
              have hkc : k.val = c := by
                have hdiv := Nat.div_add_mod k.val b
                have hq0 : k.val / b = 0 := by
                  by_contra hne
                  have : 1 ≤ k.val / b := Nat.pos_of_ne_zero hne
                  have : b * 1 ≤ b * (k.val / b) := Nat.mul_le_mul_left b this
                  omega
                rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
                exact hdiv.symm
              have hidx1 : (⟨k.val + b, by omega⟩ : Fin n) = ⟨c + b, by omega⟩ := by ext; dsimp; omega
              have hidx2 : k = ⟨c, by omega⟩ := by ext; dsimp; exact hkc
              exact (congr_arg x1 hidx1).trans (hcol_const.symm.trans (congr_arg x1 hidx2.symm))
            · have h5 : p1 + b ≤ k.val ∧ k.val < r1 + b := by omega
              rw [(hpointwise k).2.2.2.2 h5.1 h5.2]
              have hkc : k.val = c + b := by
                have hdiv := Nat.div_add_mod k.val b
                have hq1 : k.val / b = 1 := by
                  have hge1 : 1 ≤ k.val / b := by
                    by_contra h0
                    have hq0 : k.val / b = 0 := Nat.eq_zero_of_not_pos h0
                    rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
                    have : k.val < b := by rw [← hdiv]; exact Nat.mod_lt _ (by omega)
                    omega
                  have hlt2 : k.val / b < 2 := by
                    by_contra hge
                    have : b * 2 ≤ b * (k.val / b) := Nat.mul_le_mul_left b (by omega)
                    omega
                  omega
                rw [hq1, Nat.mul_one] at hdiv
                dsimp [c]; omega
              have hidx1 : (⟨k.val - b, by omega⟩ : Fin n) = ⟨c, by omega⟩ := by ext; dsimp; omega
              have hidx2 : k = ⟨c + b, by omega⟩ := by ext; dsimp; exact hkc
              exact (congr_arg x1 hidx1).trans (hcol_const.trans (congr_arg x1 hidx2.symm))
  -- Step 5: Therefore `x1` and `z1` differ ONLY on columns `< m - 1`!
  -- In particular, `m ≥ 2`!
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_eq : m = 1 := by omega
    apply hxz1
    funext k
    exact (hcol_ge_m_eq k (by omega)).symm
  -- Step 6: Identify the contiguous interval `[c_lo, c_hi] ⊆ [0, m - 2]` and row `t_row ∈ {0, 1, 2}`
  -- swapped between `x1` and `z1`!
  -- Define `t_row` and `c_lo, c_hi`:
  -- Every `s ∈ [p1, r1)` with `s % b < m - 1` has the SAME quotient `t_row = s / b`!
  have hex_diff_s : ∃ s, p1 ≤ s ∧ s < r1 ∧ s % b < m - 1 := by
    by_contra h
    push_neg at h
    apply hxz1
    funext k
    by_cases hkm : m - 1 ≤ k.val % b
    · exact (hcol_ge_m_eq k hkm).symm
    · by_cases h1 : k.val < p1
      · exact ((hpointwise k).1 h1).symm
      · by_cases h2 : r1 + b ≤ k.val
        · exact ((hpointwise k).2.1 h2).symm
        · by_cases h3 : r1 ≤ k.val ∧ k.val < p1 + b
          · exact ((hpointwise k).2.2.1 h3.1 h3.2).symm
          · by_cases h4 : p1 ≤ k.val ∧ k.val < r1
            · exfalso; have := h k.val h4.1 h4.2; omega
            · exfalso
              have h5 : p1 + b ≤ k.val ∧ k.val < r1 + b := by omega
              have hmod : (k.val - b) % b = k.val % b := by
                have : k.val = (k.val - b) + b := by omega
                conv_rhs => rw [this]; rw [Nat.add_mod_right]
              have := h (k.val - b) (by omega) (by omega)
              omega
  -- Check that `{s ∈ [p1, r1) | s % b < m - 1}` is a single contiguous interval of the form
  -- `{t_row * b + c | c ∈ [c_lo, c_hi]}` with `c_lo ≤ c_hi < m - 1` and `t_row ∈ {0, 1, 2}`!
  have hinterv : ∃ (t_row c_lo c_hi : ℕ),
      t_row ≤ 2 ∧ c_lo ≤ c_hi ∧ c_hi < m - 1 ∧
      (∀ c, c_lo ≤ c → c ≤ c_hi → c + (t_row + 1) * b < n) ∧
      (∀ s, (p1 ≤ s ∧ s < r1 ∧ s % b < m - 1) ↔
        (s / b = t_row ∧ c_lo ≤ s % b ∧ s % b ≤ c_hi)) := by
    by_cases hsame_q : p1 / b = (r1 - 1) / b
    · -- All `s ∈ [p1, r1)` have `s / b = p1 / b`, so `s % b ∈ [p1 % b, (r1 - 1) % b]`.
      -- Since no `s ∈ [p1, r1)` has `s % b = m - 1`, and some `s` has `s % b < m - 1`,
      -- ALL `s ∈ [p1, r1)` have `s % b < m - 1`!
      rcases hex_diff_s with ⟨s0, hs01, hs02, hs0m⟩
      have hdiv_s0 : s0 / b = p1 / b := by
        have h1 := Nat.div_le_div_right hs01 (c := b)
        have h2 := Nat.div_le_div_right (show s0 ≤ r1 - 1 by omega) (c := b)
        omega
      have hp_mod_lt : p1 % b < m - 1 := by
        have hdiv_p := Nat.div_add_mod p1 b
        have hdiv_s := Nat.div_add_mod s0 b
        rw [hdiv_s0] at hdiv_s
        omega
      have hr_mod_lt : (r1 - 1) % b < m - 1 := by
        by_contra hge
        push_neg at hge
        -- Then `s := (p1 / b) * b + (m - 1)` lies in `[p1, r1)` and has `s % b = m - 1`, contradiction!
        have hdiv_p := Nat.div_add_mod p1 b
        have hdiv_r := Nat.div_add_mod (r1 - 1) b
        rw [← hsame_q] at hdiv_r
        let s := b * (p1 / b) + (m - 1)
        have hs1 : p1 ≤ s := by omega
        have hs2 : s < r1 := by omega
        have hsm : s % b = m - 1 := by
          dsimp [s]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact hno_guard s hs1 hs2 hsm
      refine ⟨p1 / b, p1 % b, (r1 - 1) % b, ?_, ?_, hr_mod_lt, ?_, ?_⟩
      · have hdiv_p := Nat.div_add_mod p1 b
        have hp_lt_r : p1 < r1 := by omega
        by_contra hgt
        have : b * 3 ≤ b * (p1 / b) := Nat.mul_le_mul_left b (by omega)
        omega
      · have hdiv_p := Nat.div_add_mod p1 b
        have hdiv_r := Nat.div_add_mod (r1 - 1) b
        rw [← hsame_q] at hdiv_r
        omega
      · intro c hc1 hc2
        have hdiv_r := Nat.div_add_mod (r1 - 1) b
        rw [← hsame_q] at hdiv_r
        have hmul : (p1 / b + 1) * b = b * (p1 / b) + b := by ring
        have hr1_pos : 1 ≤ r1 := by omega
        omega
      · intro s
        have hdiv_s := Nat.div_add_mod s b
        have hdiv_p := Nat.div_add_mod p1 b
        have hdiv_r := Nat.div_add_mod (r1 - 1) b
        rw [← hsame_q] at hdiv_r
        constructor
        · rintro ⟨h1, h2, _⟩
          have hq : s / b = p1 / b := by
            have ha := Nat.div_le_div_right h1 (c := b)
            have hb' := Nat.div_le_div_right (show s ≤ r1 - 1 by omega) (c := b)
            omega
          rw [hq] at hdiv_s
          exact ⟨hq, by omega, by omega⟩
        · rintro ⟨hq, h1, h2⟩
          rw [hq] at hdiv_s
          exact ⟨by omega, by omega, by omega⟩
    · -- `p1 / b + 1 = (r1 - 1) / b` (since `r1 - p1 < b`).
      -- Since no `s ∈ [p1, r1)` has `s % b = m - 1`, we must have `p1 % b > m - 1` and `(r1 - 1) % b < m - 1`!
      rcases hex_diff_s with ⟨s0, hs01, hs02, _⟩
      have hr1_pos : 1 ≤ r1 := by omega
      have hq_succ : (r1 - 1) / b = p1 / b + 1 := by
        have hdiv_p := Nat.div_add_mod p1 b
        have hdiv_r := Nat.div_add_mod (r1 - 1) b
        have hle : p1 / b ≤ (r1 - 1) / b := Nat.div_le_div_right (by omega)
        have hlt : (r1 - 1) / b < p1 / b + 2 := by
          by_contra hge; push_neg at hge
          have : b * (p1 / b + 2) ≤ b * ((r1 - 1) / b) := Nat.mul_le_mul_left b hge
          have : b * (p1 / b + 2) = b * (p1 / b) + 2 * b := by ring
          have hp_lt : p1 % b < b := Nat.mod_lt _ (by omega)
          omega
        omega
      have hp_mod_gt : m - 1 < p1 % b := by
        by_contra hle; push_neg at hle
        have hdiv_p := Nat.div_add_mod p1 b
        have hdiv_r := Nat.div_add_mod (r1 - 1) b
        rw [hq_succ] at hdiv_r
        let s := b * (p1 / b) + (m - 1)
        have hs1 : p1 ≤ s := by omega
        have hs2 : s < r1 := by
          have : m - 1 < b := by omega
          have : b * (p1 / b + 1) = b * (p1 / b) + b := by ring
          omega
        have hsm : s % b = m - 1 := by
          dsimp [s]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact hno_guard s hs1 hs2 hsm
      have hr_mod_lt : (r1 - 1) % b < m - 1 := by
        by_contra hge; push_neg at hge
        have hdiv_p := Nat.div_add_mod p1 b
        have hdiv_r := Nat.div_add_mod (r1 - 1) b
        let s := b * ((r1 - 1) / b) + (m - 1)
        have hs1 : p1 ≤ s := by
          have : p1 % b < b := Nat.mod_lt _ (by omega)
          dsimp [s]; rw [hq_succ]
          have : b * (p1 / b + 1) = b * (p1 / b) + b := by ring
          omega
        have hs2 : s < r1 := by omega
        have hsm : s % b = m - 1 := by
          dsimp [s]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact hno_guard s hs1 hs2 hsm
      refine ⟨(r1 - 1) / b, 0, (r1 - 1) % b, ?_, Nat.zero_le _, hr_mod_lt, ?_, ?_⟩
      · have hdiv_r := Nat.div_add_mod (r1 - 1) b
        by_contra hgt
        have : b * 3 ≤ b * ((r1 - 1) / b) := Nat.mul_le_mul_left b (by omega)
        omega
      · intro c _ hc2
        have hdiv_r := Nat.div_add_mod (r1 - 1) b
        have hmul : ((r1 - 1) / b + 1) * b = b * ((r1 - 1) / b) + b := by ring
        omega
      · intro s
        have hdiv_s := Nat.div_add_mod s b
        have hdiv_p := Nat.div_add_mod p1 b
        have hdiv_r := Nat.div_add_mod (r1 - 1) b
        have hp_lt : p1 % b < b := Nat.mod_lt _ (by omega)
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hq_lo : p1 / b ≤ s / b := Nat.div_le_div_right h1
          have hq_hi : s / b ≤ (r1 - 1) / b := Nat.div_le_div_right (by omega)
          have hq_eq : s / b = (r1 - 1) / b := by
            by_contra hne
            have hsp : s / b = p1 / b := by omega
            rw [hsp] at hdiv_s
            omega
          rw [hq_eq] at hdiv_s
          exact ⟨hq_eq, Nat.zero_le _, by omega⟩
        · rintro ⟨hq, _, h2⟩
          rw [hq] at hdiv_s
          have hdiv_s' : b * (p1 / b + 1) + s % b = s := by rwa [hq_succ] at hdiv_s
          exact ⟨by nlinarith, by omega, by omega⟩
  rcases hinterv with ⟨t_row, c_lo, c_hi, ht_le, hclo_hi, hchi_lt, hrow_in, hs_iff⟩
  -- Step 7: For every column `c < m - 1`, `z1` agrees with `x1` if `c ∉ [c_lo, c_hi]`,
  -- and swaps rows `(t_row, t_row + 1)` if `c ∈ [c_lo, c_hi]`!
  have hcol_action : ∀ (c : ℕ) (hc : c < m - 1),
      (¬ (c_lo ≤ c ∧ c ≤ c_hi) →
        ∀ (j : ℕ) (hj : c + j * b < n), z1 ⟨c + j * b, hj⟩ = x1 ⟨c + j * b, hj⟩) ∧
      (∀ (hin : c_lo ≤ c ∧ c ≤ c_hi) (j : ℕ) (hj : c + j * b < n),
          if j = t_row then z1 ⟨c + j * b, hj⟩ = x1 ⟨c + (t_row + 1) * b, hrow_in c hin.1 hin.2⟩
          else if j = t_row + 1 then z1 ⟨c + j * b, hj⟩ = x1 ⟨c + t_row * b, by
            have := hrow_in c hin.1 hin.2
            have : (t_row + 1) * b = t_row * b + b := by ring
            omega⟩
          else z1 ⟨c + j * b, hj⟩ = x1 ⟨c + j * b, hj⟩) := by
    intro c hc
    have hmod_cj : ∀ j, (c + j * b) % b = c := fun j => by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv_cj : ∀ j, (c + j * b) / b = j := fun j => by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    constructor
    · intro hout j hj
      by_cases h1 : c + j * b < p1
      · exact (hpointwise ⟨c + j * b, hj⟩).1 h1
      · by_cases h2 : r1 + b ≤ c + j * b
        · exact (hpointwise ⟨c + j * b, hj⟩).2.1 h2
        · by_cases h3 : r1 ≤ c + j * b ∧ c + j * b < p1 + b
          · exact (hpointwise ⟨c + j * b, hj⟩).2.2.1 h3.1 h3.2
          · by_cases h4 : p1 ≤ c + j * b ∧ c + j * b < r1
            · exfalso
              have := (hs_iff (c + j * b)).mp ⟨h4.1, h4.2, by rw [hmod_cj]; exact hc⟩
              rw [hmod_cj] at this
              exact hout ⟨this.2.1, this.2.2⟩
            · exfalso
              have h5 : p1 + b ≤ c + j * b ∧ c + j * b < r1 + b := by omega
              have hj1 : 1 ≤ j := by
                by_contra h0; have : j = 0 := by omega
                subst this; omega
              have hsub : c + j * b - b = c + (j - 1) * b := by
                cases j with
                | zero => omega
                | succ j' => simp [Nat.succ_mul]; omega
              have := (hs_iff (c + (j - 1) * b)).mp ⟨by omega, by omega, by rw [hmod_cj]; exact hc⟩
              rw [hmod_cj] at this
              exact hout ⟨this.2.1, this.2.2⟩
    · intro hin j hj
      have hs_in : p1 ≤ c + t_row * b ∧ c + t_row * b < r1 := by
        have := (hs_iff (c + t_row * b)).mpr ⟨hdiv_cj t_row, by rw [hmod_cj]; exact hin.1,
          by rw [hmod_cj]; exact hin.2⟩
        exact ⟨this.1, this.2.1⟩
      split_ifs with hjt hjt1
      · subst hjt
        have h := (hpointwise ⟨c + j * b, hj⟩).2.2.2.1 hs_in.1 hs_in.2
        convert h using 2; ext; dsimp; ring
      · subst hjt1
        have h := (hpointwise ⟨c + (t_row + 1) * b, hj⟩).2.2.2.2 (by linarith) (by linarith)
        convert h using 2; ext; dsimp
        have : (t_row + 1) * b = t_row * b + b := by ring
        omega
      · by_cases hj_lt : j < t_row
        · have hlt : c + j * b < p1 := by
            have h1 : (j + 1) * b ≤ t_row * b := Nat.mul_le_mul_right b (by omega)
            have h2 : (j + 1) * b = j * b + b := by ring
            omega
          exact (hpointwise ⟨c + j * b, hj⟩).1 hlt
        · have hge : r1 + b ≤ c + j * b := by
            have h1 : (t_row + 2) * b ≤ j * b := Nat.mul_le_mul_right b (by omega)
            have h2 : (t_row + 2) * b = t_row * b + 2 * b := by ring
            omega
          exact (hpointwise ⟨c + j * b, hj⟩).2.1 hge
  -- Step 8: Show `nonconstCols b n z1 = nonconstCols b n x1` and `lambdaList b n z1`
  -- is obtained from `lambdaList b n x1` by a single transposition `swapOther c_fix`
  -- on a contiguous interval, and `lambdaList b n z1 ≠ lambdaList b n x1`!
  let c_fix : Fin 3 := if t_row = 1 then 0 else 2
  have hm_le_n2b : m ≤ n - 2 * b := by dsimp [m, fourRowM]; exact Nat.min_le_right _ _
  have hcol_par_sum : ∀ (c : ℕ) (hc : c < m - 1),
      (if h3 : c + 3 * b < n then
        ((x1 ⟨c, by omega⟩).val + (x1 ⟨c + b, by omega⟩).val +
         (x1 ⟨c + 2 * b, by omega⟩).val + (x1 ⟨c + 3 * b, h3⟩).val) % 2 = 0
       else
        ((x1 ⟨c, by omega⟩).val + (x1 ⟨c + b, by omega⟩).val +
         (x1 ⟨c + 2 * b, by omega⟩).val) % 2 = 0) := by
    intro c hc
    have hpar := hx1.2 c (by omega) (by omega)
    unfold colParity at hpar
    have hc2 : c + 2 * b < n := by
      have hm_le : m ≤ n - 2 * b := by dsimp [m, fourRowM]; exact Nat.min_le_right _ _
      omega
    have hcb : c < b := by omega
    split_ifs with h3
    · have hfilt : Finset.univ.filter (fun j : Fin n => j.val % b = c) =
          {⟨c, by omega⟩, ⟨c + b, by omega⟩, ⟨c + 2 * b, hc2⟩, ⟨c + 3 * b, h3⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hmod
          have hdiv := Nat.div_add_mod j.val b
          have hjlt := j.isLt
          have hq : j.val / b < 4 := by
            by_contra hge
            have : b * 4 ≤ b * (j.val / b) := Nat.mul_le_mul_left b (by omega)
            omega
          interval_cases (j.val / b)
          · left; ext; dsimp; omega
          · right; left; ext; dsimp; omega
          · right; right; left; ext; dsimp; omega
          · right; right; right; ext; dsimp; omega
        · rintro (rfl | rfl | rfl | rfl)
          · exact Nat.mod_eq_of_lt hcb
          · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hcb]
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcb]
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcb]
      rw [hfilt, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair] at hpar
      · simpa [add_assoc] using hpar
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega
    · have hfilt : Finset.univ.filter (fun j : Fin n => j.val % b = c) =
          {⟨c, by omega⟩, ⟨c + b, by omega⟩, ⟨c + 2 * b, hc2⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hmod
          have hdiv := Nat.div_add_mod j.val b
          have hjlt := j.isLt
          have hq : j.val / b < 3 := by
            by_contra hge
            have : b * 3 ≤ b * (j.val / b) := Nat.mul_le_mul_left b (by omega)
            omega
          interval_cases (j.val / b)
          · left; ext; dsimp; omega
          · right; left; ext; dsimp; omega
          · right; right; ext; dsimp; omega
        · rintro (rfl | rfl | rfl)
          · exact Nat.mod_eq_of_lt hcb
          · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hcb]
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcb]
      rw [hfilt, Finset.sum_insert, Finset.sum_pair] at hpar
      · simpa [add_assoc] using hpar
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · simp [Fin.ext_iff]; omega
  -- Check `isNonconstCol` invariance and `colLabel` transformation on each `c < m - 1`
  have hcol_lbl : ∀ (c : ℕ) (hc : c < m - 1),
      isNonconstCol b n z1 c = isNonconstCol b n x1 c ∧
      (isNonconstCol b n x1 c = true →
        colLabel b n z1 c =
          if c_lo ≤ c ∧ c ≤ c_hi then swapOther c_fix (colLabel b n x1 c)
          else colLabel b n x1 c) ∧
      ((∃ (j : ℕ) (hj : c + j * b < n), z1 ⟨c + j * b, hj⟩ ≠ x1 ⟨c + j * b, hj⟩) →
        isNonconstCol b n x1 c = true ∧ colLabel b n z1 c ≠ colLabel b n x1 c) := by
    intro c hc
    have hc2 : c + 2 * b < n := by dsimp [m, fourRowM] at hc; omega
    by_cases hin : c_lo ≤ c ∧ c ≤ c_hi
    · have hact := (hcol_action c hc).2 hin
      have hpar := hcol_par_sum c hc
      have h0 := hact 0 (by omega)
      have h1 := hact 1 (by omega)
      have h2 := hact 2 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
      by_cases h3 : c + 3 * b < n
      · rw [dif_pos h3] at hpar
        have h3act := hact 3 h3
        -- Height 4: `t_row ∈ {0, 1, 2}`
        interval_cases ht_eq : t_row
        · -- t_row = 0: swap (0, 1), c_fix = 2
          simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
            show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h0 h1 h2 h3act
          refine ⟨?_, ?_, ?_⟩
          · simp only [isNonconstCol, dif_pos hc2, dif_pos h3, h0, h1, h2, h3act]
            exact decide_eq_decide.mpr (by
              generalize x1 ⟨c, by omega⟩ = a0
              generalize x1 ⟨c + b, by omega⟩ = a1
              generalize x1 ⟨c + 2 * b, hc2⟩ = a2
              generalize x1 ⟨c + 3 * b, h3⟩ = a3
              fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> simp)
          · intro hnc
            simp only [isNonconstCol, dif_pos hc2, dif_pos h3, decide_eq_true_eq] at hnc
            have hsw := height4_swap01 _ _ _ _ hpar hnc
            simp only [colLabel, dif_pos hc2, dif_pos h3, h0, h1, h2, h3act, if_pos hin, c_fix,
              ht_eq, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
            exact hsw.2.1
          · rintro ⟨j, hj, hne⟩
            have hj_eq : j = 0 ∨ j = 1 := by
              have h := hact j hj
              by_contra hnot
              push_neg at hnot
              simp [hnot.1, hnot.2] at h
              exact hne h
            have hne01 : x1 ⟨c + b, by omega⟩ ≠ x1 ⟨c, by omega⟩ := by
              rcases hj_eq with rfl | rfl
              · simp only [Nat.zero_mul, Nat.add_zero] at hne; rwa [h0] at hne
              · simp only [Nat.one_mul] at hne; rw [h1] at hne; exact hne.symm
            have hnc : ¬ (x1 ⟨c, by omega⟩ = x1 ⟨c + b, by omega⟩ ∧
                x1 ⟨c, by omega⟩ = x1 ⟨c + 2 * b, hc2⟩ ∧
                x1 ⟨c, by omega⟩ = x1 ⟨c + 3 * b, h3⟩) := fun hc' => hne01 hc'.1.symm
            have hsw := height4_swap01 _ _ _ _ hpar hnc
            refine ⟨by simp [isNonconstCol, dif_pos hc2, dif_pos h3, hnc], ?_⟩
            simp only [colLabel, dif_pos hc2, dif_pos h3, h0, h1, h2, h3act]
            exact hsw.2.2.mp hne01
        · -- t_row = 1: swap (1, 2), c_fix = 0
          simp only [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte,
            show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
            Nat.one_mul, show (1 + 1 : ℕ) = 2 by rfl] at h0 h1 h2 h3act
          refine ⟨?_, ?_, ?_⟩
          · simp only [isNonconstCol, dif_pos hc2, dif_pos h3, h0, h1, h2, h3act]
            exact decide_eq_decide.mpr (by
              generalize x1 ⟨c, by omega⟩ = a0
              generalize x1 ⟨c + b, by omega⟩ = a1
              generalize x1 ⟨c + 2 * b, hc2⟩ = a2
              generalize x1 ⟨c + 3 * b, h3⟩ = a3
              fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> simp)
          · intro hnc
            simp only [isNonconstCol, dif_pos hc2, dif_pos h3, decide_eq_true_eq] at hnc
            have hsw := height4_swap12 _ _ _ _ hpar hnc
            simp only [colLabel, dif_pos hc2, dif_pos h3, h0, h1, h2, h3act, if_pos hin, c_fix,
              ht_eq, ↓reduceIte]
            exact hsw.2.1
          · rintro ⟨j, hj, hne⟩
            have hj_eq : j = 1 ∨ j = 2 := by
              have h := hact j hj
              by_contra hnot; push_neg at hnot
              simp [hnot.1, hnot.2] at h; exact hne h
            have hne12 : x1 ⟨c + 2 * b, hc2⟩ ≠ x1 ⟨c + b, by omega⟩ := by
              rcases hj_eq with rfl | rfl
              · simp only [Nat.one_mul] at hne; rwa [h1] at hne
              · rw [h2] at hne; exact hne.symm
            have hnc : ¬ (x1 ⟨c, by omega⟩ = x1 ⟨c + b, by omega⟩ ∧
                x1 ⟨c, by omega⟩ = x1 ⟨c + 2 * b, hc2⟩ ∧
                x1 ⟨c, by omega⟩ = x1 ⟨c + 3 * b, h3⟩) := fun hc' => hne12 (hc'.2.1.symm.trans hc'.1)
            have hsw := height4_swap12 _ _ _ _ hpar hnc
            refine ⟨by simp [isNonconstCol, dif_pos hc2, dif_pos h3, hnc], ?_⟩
            simp only [colLabel, dif_pos hc2, dif_pos h3, h0, h1, h2, h3act]
            exact hsw.2.2.mp hne12
        · -- t_row = 2: swap (2, 3), c_fix = 2
          simp only [show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 3 by omega,
            show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 3 by omega, ↓reduceIte,
            show (3 : ℕ) ≠ 2 by omega, show (2 + 1 : ℕ) = 3 by rfl] at h0 h1 h2 h3act
          refine ⟨?_, ?_, ?_⟩
          · simp only [isNonconstCol, dif_pos hc2, dif_pos h3, h0, h1, h2, h3act]
            exact decide_eq_decide.mpr (by
              generalize x1 ⟨c, by omega⟩ = a0
              generalize x1 ⟨c + b, by omega⟩ = a1
              generalize x1 ⟨c + 2 * b, hc2⟩ = a2
              generalize x1 ⟨c + 3 * b, h3⟩ = a3
              fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> simp)
          · intro hnc
            simp only [isNonconstCol, dif_pos hc2, dif_pos h3, decide_eq_true_eq] at hnc
            have hsw := height4_swap23 _ _ _ _ hpar hnc
            simp only [colLabel, dif_pos hc2, dif_pos h3, h0, h1, h2, h3act, if_pos hin, c_fix,
              ht_eq, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
            exact hsw.2.1
          · rintro ⟨j, hj, hne⟩
            have hj_eq : j = 2 ∨ j = 3 := by
              have h := hact j hj
              by_contra hnot; push_neg at hnot
              simp [hnot.1, hnot.2] at h; exact hne h
            have hne23 : x1 ⟨c + 3 * b, h3⟩ ≠ x1 ⟨c + 2 * b, hc2⟩ := by
              rcases hj_eq with rfl | rfl
              · rwa [h2] at hne
              · rw [h3act] at hne; exact hne.symm
            have hnc : ¬ (x1 ⟨c, by omega⟩ = x1 ⟨c + b, by omega⟩ ∧
                x1 ⟨c, by omega⟩ = x1 ⟨c + 2 * b, hc2⟩ ∧
                x1 ⟨c, by omega⟩ = x1 ⟨c + 3 * b, h3⟩) := fun hc' => hne23 (hc'.2.2.symm.trans hc'.2.1)
            have hsw := height4_swap23 _ _ _ _ hpar hnc
            refine ⟨by simp [isNonconstCol, dif_pos hc2, dif_pos h3, hnc], ?_⟩
            simp only [colLabel, dif_pos hc2, dif_pos h3, h0, h1, h2, h3act]
            exact hsw.2.2.mp hne23
      · -- Height 3: `t_row ∈ {0, 1}` (since `c + (t_row + 1) * b < n` and `c + 3 * b ≥ n`)
        rw [dif_neg h3] at hpar
        have ht_lt2 : t_row < 2 := by
          have := hrow_in c hin.1 hin.2
          by_contra hge
          have : 3 * b ≤ (t_row + 1) * b := Nat.mul_le_mul_right b (by omega)
          omega
        interval_cases ht_eq : t_row
        · -- t_row = 0: swap (0, 1), c_fix = 2
          simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
            show (2 : ℕ) ≠ 1 by omega, Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h0 h1 h2
          refine ⟨?_, ?_, ?_⟩
          · simp only [isNonconstCol, dif_pos hc2, dif_neg h3, h0, h1, h2]
            exact decide_eq_decide.mpr (by
              generalize x1 ⟨c, by omega⟩ = a0
              generalize x1 ⟨c + b, by omega⟩ = a1
              generalize x1 ⟨c + 2 * b, hc2⟩ = a2
              fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp)
          · intro hnc
            simp only [isNonconstCol, dif_pos hc2, dif_neg h3, decide_eq_true_eq] at hnc
            have hsw := height3_swap01 _ _ _ hpar hnc
            simp only [colLabel, dif_pos hc2, dif_neg h3, h0, h1, h2, if_pos hin, c_fix,
              ht_eq, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
            exact hsw.2.1
          · rintro ⟨j, hj, hne⟩
            have hj_eq : j = 0 ∨ j = 1 := by
              have h := hact j hj
              by_contra hnot; push_neg at hnot
              simp [hnot.1, hnot.2] at h; exact hne h
            have hne01 : x1 ⟨c + b, by omega⟩ ≠ x1 ⟨c, by omega⟩ := by
              rcases hj_eq with rfl | rfl
              · simp only [Nat.zero_mul, Nat.add_zero] at hne; rwa [h0] at hne
              · simp only [Nat.one_mul] at hne; rw [h1] at hne; exact hne.symm
            have hnc : ¬ (x1 ⟨c, by omega⟩ = x1 ⟨c + b, by omega⟩ ∧
                x1 ⟨c, by omega⟩ = x1 ⟨c + 2 * b, hc2⟩) := fun hc' => hne01 hc'.1.symm
            have hsw := height3_swap01 _ _ _ hpar hnc
            refine ⟨by simp [isNonconstCol, dif_pos hc2, dif_neg h3, hnc], ?_⟩
            simp only [colLabel, dif_pos hc2, dif_neg h3, h0, h1, h2]
            exact hsw.2.2.mp hne01
        · -- t_row = 1: swap (1, 2), c_fix = 0
          simp only [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte,
            show (2 : ℕ) ≠ 1 by omega, Nat.one_mul, show (1 + 1 : ℕ) = 2 by rfl] at h0 h1 h2
          refine ⟨?_, ?_, ?_⟩
          · simp only [isNonconstCol, dif_pos hc2, dif_neg h3, h0, h1, h2]
            exact decide_eq_decide.mpr (by
              generalize x1 ⟨c, by omega⟩ = a0
              generalize x1 ⟨c + b, by omega⟩ = a1
              generalize x1 ⟨c + 2 * b, hc2⟩ = a2
              fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp)
          · intro hnc
            simp only [isNonconstCol, dif_pos hc2, dif_neg h3, decide_eq_true_eq] at hnc
            have hsw := height3_swap12 _ _ _ hpar hnc
            simp only [colLabel, dif_pos hc2, dif_neg h3, h0, h1, h2, if_pos hin, c_fix,
              ht_eq, ↓reduceIte]
            exact hsw.2.1
          · rintro ⟨j, hj, hne⟩
            have hj_eq : j = 1 ∨ j = 2 := by
              have h := hact j hj
              by_contra hnot; push_neg at hnot
              simp [hnot.1, hnot.2] at h; exact hne h
            have hne12 : x1 ⟨c + 2 * b, hc2⟩ ≠ x1 ⟨c + b, by omega⟩ := by
              rcases hj_eq with rfl | rfl
              · simp only [Nat.one_mul] at hne; rwa [h1] at hne
              · rw [h2] at hne; exact hne.symm
            have hnc : ¬ (x1 ⟨c, by omega⟩ = x1 ⟨c + b, by omega⟩ ∧
                x1 ⟨c, by omega⟩ = x1 ⟨c + 2 * b, hc2⟩) := fun hc' => hne12 (hc'.2.symm.trans hc'.1)
            have hsw := height3_swap12 _ _ _ hpar hnc
            refine ⟨by simp [isNonconstCol, dif_pos hc2, dif_neg h3, hnc], ?_⟩
            simp only [colLabel, dif_pos hc2, dif_neg h3, h0, h1, h2]
            exact hsw.2.2.mp hne12
    · -- `c ∉ [c_lo, c_hi]`: column `c` is completely identical in `x1` and `z1`
      have hact := (hcol_action c hc).1 hin
      have h0 := hact 0 (by omega); simp only [Nat.zero_mul, Nat.add_zero] at h0
      have h1 := hact 1 (by omega); simp only [Nat.one_mul] at h1
      have h2 := hact 2 hc2
      refine ⟨?_, ?_, ?_⟩
      · simp only [isNonconstCol, dif_pos hc2]
        by_cases h3 : c + 3 * b < n
        · have h3act := hact 3 h3
          simp [dif_pos h3, h0, h1, h2, h3act]
        · simp [dif_neg h3, h0, h1, h2]
      · intro _
        simp only [colLabel, dif_pos hc2, if_neg hin]
        by_cases h3 : c + 3 * b < n
        · have h3act := hact 3 h3
          simp [dif_pos h3, h0, h1, h2, h3act]
        · simp [dif_neg h3, h0, h1, h2]
      · rintro ⟨j, hj, hne⟩
        exact absurd (hact j hj) hne
  -- Step 9: Deduce `nonconstCols b n z1 = nonconstCols b n x1` and apply Theorem 1!
  have hnc_eq : nonconstCols b n z1 = nonconstCols b n x1 := by
    unfold nonconstCols
    refine List.filter_congr fun c hc => ?_
    exact (hcol_lbl c (List.mem_range.mp hc)).1
  let Lx := lambdaList b n x1
  let Lz := lambdaList b n z1
  have hlen_eq : Lz.length = Lx.length := by
    simp [Lx, Lz, lambdaList, hnc_eq]
  have hlen_le : Lx.length ≤ m - 1 := by
    calc Lx.length = (nonconstCols b n x1).length := List.length_map _
      _ ≤ (List.range (m - 1)).length := List.length_filter_le _ _
      _ = m - 1 := List.length_range
  let ux : Fin Lx.length → Fin 3 := fun i => Lx[i.val]
  let uz : Fin Lx.length → Fin 3 := fun i => Lz[i.val]'(by omega)
  have hchi_eq_z : fourRowColor b n z1 = chi (m - 1) uz := by
    unfold fourRowColor
    exact chi_congr hlen_eq _ _ (fun _ _ => rfl)
  -- Show `ux ≠ uz`
  have hux_ne : ux ≠ uz := by
    have hex_k : ∃ k : Fin n, z1 k ≠ x1 k := by
      by_contra h; push_neg at h; exact hxz1 (funext fun k => (h k).symm)
    rcases hex_k with ⟨k, hkne⟩
    have hc_lt : k.val % b < m - 1 := by
      by_contra hge; push_neg at hge; exact hkne (hcol_ge_m_eq k hge)
    have hdiv := Nat.div_add_mod k.val b
    have hcomm := Nat.mul_comm b (k.val / b)
    have hne_col : ∃ (j : ℕ) (hj : k.val % b + j * b < n),
        z1 ⟨k.val % b + j * b, hj⟩ ≠ x1 ⟨k.val % b + j * b, hj⟩ := by
      refine ⟨k.val / b, by omega, ?_⟩
      have hidx : (⟨k.val % b + k.val / b * b, by omega⟩ : Fin n) = k := by ext; dsimp; omega
      rwa [hidx]
    have hlbl_ne := (hcol_lbl (k.val % b) hc_lt).2.2 hne_col
    have hmem_nc : k.val % b ∈ nonconstCols b n x1 :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hc_lt, hlbl_ne.1⟩
    rw [List.mem_iff_getElem] at hmem_nc
    rcases hmem_nc with ⟨idx, hidx, hget⟩
    intro heq_u
    have hidx_L : idx < Lx.length := by simpa [Lx, lambdaList] using hidx
    have hval := congr_fun heq_u ⟨idx, hidx_L⟩
    simp only [ux, uz, Lx, Lz, lambdaList, List.getElem_map] at hval
    have hget_z : (nonconstCols b n z1)[idx]'(by rwa [hnc_eq]) = k.val % b := by
      simp [hnc_eq, hget]
    rw [hget, hget_z] at hval
    exact hlbl_ne.2 hval.symm
  -- Show `IsIntervalTransposition ux uz c_fix a b_idx` for some contiguous `[a, b_idx]`
  have hpw_nc : List.Pairwise (· < ·) (nonconstCols b n x1) :=
    List.pairwise_lt_range.filter _
  let activeIdx : Finset (Fin Lx.length) := Finset.univ.filter (fun i =>
    let c := (nonconstCols b n x1)[i.val]'(by simpa [Lx, lambdaList] using i.isLt)
    c_lo ≤ c ∧ c ≤ c_hi)
  have hactive_ne : activeIdx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hux_ne
    funext i
    have hni : i ∉ activeIdx := by rw [hemp]; simp
    simp only [activeIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hni
    have hi_nc : i.val < (nonconstCols b n x1).length := by simpa [Lx, lambdaList] using i.isLt
    let c := (nonconstCols b n x1)[i.val]'hi_nc
    have hc_mem := List.mem_filter.mp (List.getElem_mem hi_nc)
    have hlbl := (hcol_lbl c (List.mem_range.mp hc_mem.1)).2.1 hc_mem.2
    rw [if_neg hni] at hlbl
    simp only [ux, uz, Lx, Lz, lambdaList, List.getElem_map]
    have hget_z : (nonconstCols b n z1)[i.val]'(by rwa [hnc_eq]) = c := by simp [hnc_eq, c]
    rw [hget_z, hlbl]
  let aFin := activeIdx.min' hactive_ne
  let bFin := activeIdx.max' hactive_ne
  have hint : IsIntervalTransposition ux uz c_fix aFin.val bFin.val := by
    refine ⟨Finset.min'_le activeIdx bFin (Finset.max'_mem activeIdx hactive_ne), bFin.isLt, ?_⟩
    intro i
    have hi_nc : i.val < (nonconstCols b n x1).length := by simpa [Lx, lambdaList] using i.isLt
    let c := (nonconstCols b n x1)[i.val]'hi_nc
    have hc_mem := List.mem_filter.mp (List.getElem_mem hi_nc)
    have hlbl := (hcol_lbl c (List.mem_range.mp hc_mem.1)).2.1 hc_mem.2
    have hiff : (aFin.val ≤ i.val ∧ i.val ≤ bFin.val) ↔ (c_lo ≤ c ∧ c ≤ c_hi) := by
      constructor
      · rintro ⟨h1, h2⟩
        have ha_mem := (Finset.mem_filter.mp (Finset.min'_mem activeIdx hactive_ne)).2
        have hb_mem := (Finset.mem_filter.mp (Finset.max'_mem activeIdx hactive_ne)).2
        have ha_nc : aFin.val < (nonconstCols b n x1).length := by simpa [Lx, lambdaList] using aFin.isLt
        have hb_nc : bFin.val < (nonconstCols b n x1).length := by simpa [Lx, lambdaList] using bFin.isLt
        have hle1 := (pairwise_lt_getElem_add_le _ hpw_nc aFin.val i.val ha_nc hi_nc h1).1
        have hle2 := (pairwise_lt_getElem_add_le _ hpw_nc i.val bFin.val hi_nc hb_nc h2).1
        exact ⟨le_trans ha_mem.1 hle1, le_trans hle2 hb_mem.2⟩
      · intro hc_in
        have hi_mem : i ∈ activeIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_in⟩
        exact ⟨Finset.min'_le activeIdx i hi_mem, Finset.le_max' activeIdx i hi_mem⟩
    simp only [ux, uz, Lx, Lz, lambdaList, List.getElem_map]
    have hget_z : (nonconstCols b n z1)[i.val]'(by rwa [hnc_eq]) = c := by simp [hnc_eq, c]
    rw [hget_z, hlbl]
    by_cases h1 : aFin.val ≤ i.val ∧ i.val ≤ bFin.val
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
  refine ⟨hm2, ?_⟩
  rw [hchi_eq_z]
  exact ternary_interval_transposition_separating hlen_le hux_ne hint

end Correctness

section SizeAndRedundancy

/-- **Theorem 2 (Size Bound).**
    For `b ≥ 1`, `2b < n ≤ 4b`, with `m = min(b, n - 2b)` and `g = 2` (`n < 4b`) or `3` (`n = 4b`):
    1. If `m = 1`, `B_b(n) ≥ 2^{n - b - g}`.
    2. For all `2b < n ≤ 4b`, `3(5m + 4) * B_b(n) ≥ 2^{n - b - g}`. -/
theorem fourRow_size_bound_m1 {b n : ℕ} (hb : 1 ≤ b) (hlo : 2 * b < n) (hhi : n ≤ 4 * b)
    (hm1 : fourRowM b n = 1) :
    2 ^ (n - b - fourRowG b n) ≤ maxExactBurstCodeSize 2 b n := by
  let C : Finset (Word 2 n) := Finset.univ.filter (fun x => IsAdmissible b n x)
  have hC : IsExactBurstCode b C := by
    intro x hx z hz hxz
    by_contra hnd
    have := (fourRow_code_correct hb hlo hhi
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hz).2 hxz hnd).1
    omega
  rw [← card_admissible hb hlo hhi]
  exact card_le_maxExactBurstCodeSize hC

theorem fourRow_size_bound {b n : ℕ} (hb : 1 ≤ b) (hlo : 2 * b < n) (hhi : n ≤ 4 * b) :
    2 ^ (n - b - fourRowG b n) ≤ 3 * (5 * fourRowM b n + 4) * maxExactBurstCodeSize 2 b n := by
  let m := fourRowM b n
  have hm1 : 1 ≤ m := by simp [m, fourRowM]; omega
  let A : Finset (Word 2 n) := Finset.univ.filter (fun x => IsAdmissible b n x)
  let Colors := ZMod 3 × ZMod (5 * (m - 1) + 9)
  have hCol_card : Fintype.card Colors = 3 * (5 * m + 4) := by
    dsimp [Colors]
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have : 5 * (m - 1) + 9 = 5 * m + 4 := by omega
    rw [this]
  have hCol_pos : 0 < Fintype.card Colors := by rw [hCol_card]; omega
  -- Pigeonhole: there is a color `c` whose fiber `A.filter (fourRowColor b n · = c)` has
  -- `Fintype.card Colors * fiber.card ≥ A.card`!
  have hsum : ∑ col : Colors, (A.filter (fun x => fourRowColor b n x = col)).card = A.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro c1 _ c2 _ hne
      exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
  have hex : ∃ col : Colors,
      A.card ≤ Fintype.card Colors * (A.filter (fun x => fourRowColor b n x = col)).card := by
    by_contra hall
    push_neg at hall
    have hlt : ∑ col : Colors, (A.filter (fun x => fourRowColor b n x = col)).card *
        Fintype.card Colors < ∑ _col : Colors, A.card := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun col _ => ?_
      have := hall col
      linarith
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  rcases hex with ⟨col, hcol⟩
  let C := A.filter (fun x => fourRowColor b n x = col)
  have hC : IsExactBurstCode b C := by
    intro x hx z hz hxz
    by_contra hnd
    have hax := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have haz := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    have hcx := (Finset.mem_filter.mp hx).2
    have hcz := (Finset.mem_filter.mp hz).2
    exact (fourRow_code_correct hb hlo hhi hax haz hxz hnd).2 (hcx.trans hcz.symm)
  have hle : C.card ≤ maxExactBurstCodeSize 2 b n := card_le_maxExactBurstCodeSize hC
  rw [card_admissible hb hlo hhi, hCol_card] at hcol
  exact le_trans hcol (Nat.mul_le_mul_left _ hle)

/-- Helper integer inequality: for `1 ≤ b` and `2b < n ≤ 4b`,
    `2^g * 3 * (5m + 4) ≤ 72 * (n - 2b + 1)`. -/
lemma fourRow_const_72 {b n : ℕ} (hb : 1 ≤ b) (hlo : 2 * b < n) (hhi : n ≤ 4 * b) :
    2 ^ fourRowG b n * (3 * (5 * fourRowM b n + 4)) ≤ 72 * (n - 2 * b + 1) := by
  unfold fourRowG fourRowM
  split_ifs with hlt
  · have : min b (n - 2 * b) ≤ n - 2 * b := Nat.min_le_right _ _
    omega
  · have hn4 : n = 4 * b := by omega
    subst hn4
    have : min b (4 * b - 2 * b) = b := by omega
    rw [this]
    omega

/-- **Theorem 2 (Absolute-Constant Redundancy Bracket for `b ≤ n ≤ 4b`).**
    For every `b ≥ 1` and `b ≤ n ≤ 4b`,
    `b + log₂(1 + max(0, n - 2b)) - 1 ≤ r_b^{exact}(n) ≤ b + log₂(1 + max(0, n - 2b)) + log₂ 72`. -/
theorem fourRow_redundancy_bracket {b n : ℕ} (hb : 1 ≤ b) (hlo : b ≤ n) (hhi : n ≤ 4 * b) :
    (b : ℝ) + Real.logb 2 ((1 + (n - 2 * b) : ℕ) : ℝ) - 1 ≤ exactBurstRedundancy 2 b n ∧
    exactBurstRedundancy 2 b n ≤
      (b : ℝ) + Real.logb 2 ((1 + (n - 2 * b) : ℕ) : ℝ) + Real.logb 2 72 := by
  by_cases hn2b : n ≤ 2 * b
  · have hsub : n - 2 * b = 0 := by omega
    rw [hsub, Nat.add_zero, Nat.cast_one, Real.logb_one, add_zero]
    rw [exactBurst_short_regime_redundancy (by omega) hlo hn2b, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num), mul_one]
    have h72 : (0 : ℝ) ≤ Real.logb 2 72 :=
      Real.logb_nonneg (by norm_num) (by norm_num)
    constructor <;> linarith
  · push_neg at hn2b
    constructor
    · -- Lower bound from Proposition 1(2)
      have hlow := exactBurst_redundancy_lower (q := 2) (b := b) (n := n) (by omega) hb (by omega)
      rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at hlow
      have hhalf : Real.logb 2 (1 - 1 / (2 : ℝ)) = -1 := by
        have h1 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
        rw [h1, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      rw [hhalf] at hlow
      rw [Nat.add_comm 1 (n - 2 * b)]
      linarith
    · -- Upper bound from `fourRow_size_bound` + `fourRow_const_72`
      unfold exactBurstRedundancy
      rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one]
      have hsz := fourRow_size_bound hb hn2b hhi
      have h72 := fourRow_const_72 hb hn2b hhi
      have hg_le : b + fourRowG b n ≤ n := by
        unfold fourRowG; split_ifs <;> omega
      have hB_pos : (0 : ℝ) < (maxExactBurstCodeSize 2 b n : ℝ) := by
        exact_mod_cast maxExactBurstCodeSize_pos (by omega : 1 ≤ 2)
      -- `2^n ≤ 72 * (1 + (n - 2b)) * 2^b * B_b(n)`
      have hmul_nat : 2 ^ n ≤ 72 * (1 + (n - 2 * b)) * 2 ^ b * maxExactBurstCodeSize 2 b n := by
        have h1 : 2 ^ n = 2 ^ b * (2 ^ fourRowG b n * 2 ^ (n - b - fourRowG b n)) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
        rw [h1]
        calc 2 ^ b * (2 ^ fourRowG b n * 2 ^ (n - b - fourRowG b n))
            ≤ 2 ^ b * (2 ^ fourRowG b n * (3 * (5 * fourRowM b n + 4) * maxExactBurstCodeSize 2 b n)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsz)
          _ = 2 ^ b * ((2 ^ fourRowG b n * (3 * (5 * fourRowM b n + 4))) * maxExactBurstCodeSize 2 b n) := by
              ring
          _ ≤ 2 ^ b * ((72 * (n - 2 * b + 1)) * maxExactBurstCodeSize 2 b n) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h72)
          _ = 72 * (1 + (n - 2 * b)) * 2 ^ b * maxExactBurstCodeSize 2 b n := by ring
      have hmul_R : (2 : ℝ) ^ n ≤
          (72 : ℝ) * ((1 + (n - 2 * b) : ℕ) : ℝ) * (2 : ℝ) ^ b * (maxExactBurstCodeSize 2 b n : ℝ) := by
        exact_mod_cast hmul_nat
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmul_R
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_mul (by positivity) hB_pos.ne',
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      linarith

end SizeAndRedundancy

end InfoTheory.PaperProofs.BurstDeletionExactRedundancy
