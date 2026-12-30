import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseAchievability2

/-!
# Theorem 3(1) Part 3: Union Bound Over Delays and `C_async(W) ⊆ C_α(W)`

Combines `CollapseAchievability.lean` and `CollapseAchievability2.lean` to prove:
1. `exists_good_shift_code`: given a short Farkas–Kói code and prefixed GV outer codes,
   McDiarmid + Markov + union bound over all `(d + 1)²` delay pairs produces a single
   deterministic shift vector `z` achieving `asyncMacBlockError ≤ ε` uniformly over all delays.
2. `theorem3_part1`: `FarkasKoi2014Input W → McDiarmid1989Input → ∀ α ∈ [0, 1), C_async(W) ⊆ C_α(W)`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### 1. Deterministic Block/Base Index for Eligible Nominal Times -/

/-- Deterministic block indicator (`0` = prev, `1` = curr, `2` = next) for a user-eligible
    nominal index `a`. -/
def eligBlock (m n L δ a : ℕ) : Fin 3 :=
  if (a + L + 1) * m ≤ δ then ⟨0, by omega⟩
  else if δ + m ≤ (a - L) * m ∧ (a + L + 1) * m ≤ δ + n then ⟨1, by omega⟩
  else ⟨2, by omega⟩

/-- Deterministic short-block base index for a user-eligible nominal index `a`. -/
def eligBase (m n L δ a : ℕ) : ℕ :=
  if (a + L + 1) * m ≤ δ then
    let N := n - δ + (a - L) * m
    if N % m = 0 then N / m - 1 else N / m
  else if δ + m ≤ (a - L) * m ∧ (a + L + 1) * m ≤ δ + n then
    let N := (a - L) * m - δ
    if N % m = 0 then N / m - 1 else N / m
  else
    let N := (a - L) * m - δ - n
    if N % m = 0 then N / m - 1 else N / m

/-- Deterministic short delay residue `r_fk : Fin m` for a user-eligible nominal index `a`. -/
def eligRes {m : ℕ} (hm : 0 < m) (n L δ a : ℕ) : Fin m :=
  let N :=
    if (a + L + 1) * m ≤ δ then n - δ + (a - L) * m
    else if δ + m ≤ (a - L) * m ∧ (a + L + 1) * m ≤ δ + n then (a - L) * m - δ
    else (a - L) * m - δ - n
  if h0 : N % m = 0 then ⟨0, hm⟩ else ⟨m - N % m, by have := Nat.mod_lt N hm; omega⟩

/-- On each of the 3 blocks, `a ↦ eligBase m n L δ a` is strictly increasing (adds 1 when `a`
    increases by 1), so for any `r : ℕ`, at most `2 * L + 2` values of `a` in a given block
    satisfy `eligBase ≤ r < eligBase + (2 * L + 2)`. -/
lemma eligBase_add_eq {m n L δ a : ℕ} (hm : 0 < m) (ha : L ≤ a) :
    (δ + m ≤ (a - L) * m ∧ (a + L + 1) * m ≤ δ + n →
      eligBase m n L δ a + L + 1 = a - δ / m) ∧
    (δ + n + m ≤ (a - L) * m →
      eligBase m n L δ a + L + 1 = a - (δ + n) / m) := by
  have hmul : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
    rw [← add_mul]; congr 1; omega
  have hpos : m ≤ (2 * L + 1) * m := Nat.le_mul_of_pos_left m (by omega)
  refine ⟨?_, ?_⟩
  · intro ⟨h1, h2⟩
    have hnot1 : ¬ (a + L + 1) * m ≤ δ := by omega
    unfold eligBase; rw [if_neg hnot1, if_pos ⟨h1, h2⟩]; dsimp only
    have hδeq : δ = (δ / m) * m + δ % m := (Nat.div_add_mod' δ m).symm
    have hδr : δ % m < m := Nat.mod_lt δ hm
    have hq_le : δ / m + L + 1 ≤ a := by
      have : (δ / m + 1) * m ≤ (a - L) * m := by rw [add_mul, one_mul]; omega
      have := Nat.le_of_mul_le_mul_right this hm; omega
    by_cases hr : δ % m = 0
    · have hsub : (a - L) * m - δ = (a - L - δ / m) * m := by
        conv_lhs => rw [hδeq, hr, add_zero]
        rw [← Nat.sub_mul]
      rw [hsub, Nat.mul_mod_left, if_pos rfl, Nat.mul_div_cancel _ hm]; omega
    · have hsub : (a - L) * m - δ = (a - L - δ / m - 1) * m + (m - δ % m) := by
        have : (a - L - δ / m - 1) * m + m = (a - L - δ / m) * m := by rw [← Nat.succ_mul]; congr 1; omega
        have : (a - L - δ / m) * m + (δ / m) * m = (a - L) * m := by rw [← add_mul]; congr 1; omega
        omega
      have hmod : ((a - L) * m - δ) % m = m - δ % m := by
        rw [hsub, mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ((a - L) * m - δ) / m = a - L - δ / m - 1 := by
        have hlt : m - δ % m < m := by omega
        rw [hsub, mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, add_zero]
      rw [hmod, if_neg (by omega), hdiv]; omega
  · intro h3
    have hnot1 : ¬ (a + L + 1) * m ≤ δ := by omega
    have hnot2 : ¬ (δ + m ≤ (a - L) * m ∧ (a + L + 1) * m ≤ δ + n) := by omega
    unfold eligBase; rw [if_neg hnot1, if_neg hnot2]; dsimp only
    have hsub_eq : (a - L) * m - δ - n = (a - L) * m - (δ + n) := by omega
    rw [hsub_eq]
    have hdeq : δ + n = ((δ + n) / m) * m + (δ + n) % m := (Nat.div_add_mod' (δ + n) m).symm
    have hdr : (δ + n) % m < m := Nat.mod_lt (δ + n) hm
    have hq_le : (δ + n) / m + L + 1 ≤ a := by
      have : ((δ + n) / m + 1) * m ≤ (a - L) * m := by rw [add_mul, one_mul]; omega
      have := Nat.le_of_mul_le_mul_right this hm; omega
    by_cases hr : (δ + n) % m = 0
    · have hsub : (a - L) * m - (δ + n) = (a - L - (δ + n) / m) * m := by
        conv_lhs => rw [hdeq, hr, add_zero]
        rw [← Nat.sub_mul]
      rw [hsub, Nat.mul_mod_left, if_pos rfl, Nat.mul_div_cancel _ hm]; omega
    · have hsub : (a - L) * m - (δ + n) = (a - L - (δ + n) / m - 1) * m + (m - (δ + n) % m) := by
        have : (a - L - (δ + n) / m - 1) * m + m = (a - L - (δ + n) / m) * m := by rw [← Nat.succ_mul]; congr 1; omega
        have : (a - L - (δ + n) / m) * m + ((δ + n) / m) * m = (a - L) * m := by rw [← add_mul]; congr 1; omega
        omega
      have hmod : ((a - L) * m - (δ + n)) % m = m - (δ + n) % m := by
        rw [hsub, mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ((a - L) * m - (δ + n)) / m = a - L - (δ + n) / m - 1 := by
        have hlt : m - (δ + n) % m < m := by omega
        rw [hsub, mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, add_zero]
      rw [hmod, if_neg (by omega), hdiv]; omega

/-- Strict injectivity of `a ↦ eligBase m n L δ a` on each of the 3 blocks (`which ∈ {0, 1, 2}`),
    with exact `base(a') - base(a) = a' - a` when both are user-eligible in the same block. -/
lemma eligBase_inj_same_block {B m n d L δ a a' : ℕ} (hm : 0 < m) (hBm : B * m ≤ n)
    (ha : isUserElig B m n d L δ a) (ha' : isUserElig B m n d L δ a')
    (hblk : eligBlock m n L δ a = eligBlock m n L δ a')
    (hbase : eligBase m n L δ a = eligBase m n L δ a') : a = a' := by
  have hL1 := ha.1; have hL2 := ha'.1
  have hmul1 : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
    rw [← add_mul]; congr 1; omega
  have hmul2 : (a' - L) * m + (2 * L + 1) * m = (a' + L + 1) * m := by
    rw [← add_mul]; congr 1; omega
  have hpos : m ≤ (2 * L + 1) * m := Nat.le_mul_of_pos_left m (by omega)
  rcases ha.2.2 with h1 | h1 | h1 <;> rcases ha'.2.2 with h2 | h2 | h2
  · -- Both block 0
    have he1 : eligBase m n L δ a = (if (n - δ) % m = 0 then (n - δ) / m + (a - L) - 1 else (n - δ) / m + (a - L)) := by
      unfold eligBase; rw [if_pos h1.1]; dsimp only
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hm]
    have he2 : eligBase m n L δ a' = (if (n - δ) % m = 0 then (n - δ) / m + (a' - L) - 1 else (n - δ) / m + (a' - L)) := by
      unfold eligBase; rw [if_pos h2.1]; dsimp only
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hm]
    rw [he1, he2] at hbase
    have hpos1 : 1 ≤ (n - δ) / m + (a - L) := by
      have : 1 ≤ (n - δ + (a - L) * m) / m := Nat.div_pos h1.2.1 hm
      rwa [Nat.add_mul_div_right _ _ hm] at this
    have hpos2 : 1 ≤ (n - δ) / m + (a' - L) := by
      have : 1 ≤ (n - δ + (a' - L) * m) / m := Nat.div_pos h2.2.1 hm
      rwa [Nat.add_mul_div_right _ _ hm] at this
    split_ifs at hbase <;> omega
  · exfalso; unfold eligBlock at hblk
    rw [if_pos h1.1, if_neg (by omega), if_pos ⟨h2.1, by omega⟩] at hblk
    exact absurd (congrArg Fin.val hblk) (by decide)
  · exfalso; unfold eligBlock at hblk
    rw [if_pos h1.1, if_neg (by omega), if_neg (by omega)] at hblk
    exact absurd (congrArg Fin.val hblk) (by decide)
  · exfalso; unfold eligBlock at hblk
    rw [if_pos h2.1, if_neg (by omega), if_pos ⟨h1.1, by omega⟩] at hblk
    exact absurd (congrArg Fin.val hblk) (by decide)
  · -- Both block 1
    have hB1 : eligBase m n L δ a + L + 1 = a - δ / m :=
      (eligBase_add_eq hm hL1).1 ⟨h1.1, by omega⟩
    have hB2 : eligBase m n L δ a' + L + 1 = a' - δ / m :=
      (eligBase_add_eq hm hL2).1 ⟨h2.1, by omega⟩
    have hq1 : δ / m ≤ a := by
      have : (δ / m) * m ≤ (a - L) * m := le_trans (Nat.div_mul_le_self δ m) (by omega)
      have := Nat.le_of_mul_le_mul_right this hm; omega
    have hq2 : δ / m ≤ a' := by
      have : (δ / m) * m ≤ (a' - L) * m := le_trans (Nat.div_mul_le_self δ m) (by omega)
      have := Nat.le_of_mul_le_mul_right this hm; omega
    omega
  · exfalso; unfold eligBlock at hblk
    rw [if_neg (by omega), if_pos ⟨h1.1, by omega⟩, if_neg (by omega), if_neg (by omega)] at hblk
    exact absurd (congrArg Fin.val hblk) (by decide)
  · exfalso; unfold eligBlock at hblk
    rw [if_pos h2.1, if_neg (by omega), if_neg (by omega)] at hblk
    exact absurd (congrArg Fin.val hblk) (by decide)
  · exfalso; unfold eligBlock at hblk
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h2.1, by omega⟩] at hblk
    exact absurd (congrArg Fin.val hblk) (by decide)
  · -- Both block 2
    have hB1 : eligBase m n L δ a + L + 1 = a - (δ + n) / m :=
      (eligBase_add_eq hm hL1).2 h1.1
    have hB2 : eligBase m n L δ a' + L + 1 = a' - (δ + n) / m :=
      (eligBase_add_eq hm hL2).2 h2.1
    have hq1 : (δ + n) / m ≤ a := by
      have : ((δ + n) / m) * m ≤ (a - L) * m := le_trans (Nat.div_mul_le_self (δ + n) m) (by omega)
      have := Nat.le_of_mul_le_mul_right this hm; omega
    have hq2 : (δ + n) / m ≤ a' := by
      have : ((δ + n) / m) * m ≤ (a' - L) * m := le_trans (Nat.div_mul_le_self (δ + n) m) (by omega)
      have := Nat.le_of_mul_le_mul_right this hm; omega
    omega

/-- For any `r : ℕ`, at most `6 * L + 6` user-eligible nominal indices `a` in any `Finset ℕ`
    have `eligBase m n L δ a ≤ r ∧ r < eligBase m n L δ a + (2 * L + 2)`. -/
lemma card_eligBase_covering_le {B m n d L δ : ℕ} (hm : 0 < m) (hBm : B * m ≤ n)
    (S : Finset ℕ) (hS : ∀ a ∈ S, isUserElig B m n d L δ a) (r : ℕ) :
    (S.filter (fun a => eligBase m n L δ a ≤ r ∧ r < eligBase m n L δ a + (2 * L + 2))).card ≤
      6 * L + 6 := by
  let T := S.filter (fun a => eligBase m n L δ a ≤ r ∧ r < eligBase m n L δ a + (2 * L + 2))
  have hinj : Set.InjOn (fun a => (eligBlock m n L δ a, r - eligBase m n L δ a)) (T : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, T] at ha hb
    rcases Prod.mk.inj hab with ⟨hblk, hsub⟩
    have hbase : eligBase m n L δ a = eligBase m n L δ b := by omega
    exact eligBase_inj_same_block hm hBm (hS a ha.1) (hS b hb.1) hblk hbase
  have hmaps : Set.MapsTo (fun a => (eligBlock m n L δ a, r - eligBase m n L δ a)) (T : Set ℕ)
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (2 * L + 2) : Finset (Fin 3 × ℕ)) : Set (Fin 3 × ℕ)) := by
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, T] at ha
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    omega
  have hcard := Finset.card_le_card_of_injOn
    (f := fun a => (eligBlock m n L δ a, r - eligBase m n L δ a))
    (s := T) (t := (Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (2 * L + 2)) hmaps hinj
  simpa [Finset.card_product, Finset.card_range, show 3 * (2 * L + 2) = 6 * L + 6 by ring] using hcard

/-! ### 2. `shiftedSym` matches `fkWindowSym` with the Explicit `eligBlock`/`eligBase`/`eligRes` -/

/-- Explicit version of `shiftedSym_eq_fkWindowSym` using `eligBlock`, `eligBase`, `eligRes`. -/
lemma shiftedSym_eq_fkWindowSym_explicit {X : Type*} {B m n d L M : ℕ}
    (hm : 0 < m) (hM : 0 < M) (hd : d < n) (hBm : B * m ≤ n)
    (enc : Fin M → Fin m → X) (x₀ : X)
    (w_prev w_curr w_next z : Fin B → Fin M)
    {δ a : ℕ} (hδ : δ ≤ d) (helig : isUserElig B m n d L δ a) :
    eligBase m n L δ a + (2 * L + 1) < B ∧
    (∀ t : Fin ((2 * L + 1) * m),
      let w := match eligBlock m n L δ a with
        | ⟨0, _⟩ => w_prev | ⟨1, _⟩ => w_curr | ⟨2, _⟩ => w_next
      shiftedSym hd (fun idx : Fin 3 => shiftedLongEnc hm hM enc x₀ (match idx with
          | ⟨0, _⟩ => w_prev | ⟨1, _⟩ => w_curr | ⟨2, _⟩ => w_next) z)
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ δ hδ
        ⟨(a - L) * m + t.val, by
          have := helig.1; have := helig.2.1; have := t.isLt
          have h1 : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
            rw [← add_mul]; congr 1; omega
          omega⟩ =
      fkWindowSym hm enc
        (fun blk : Fin (2 * L + 2) =>
          shiftAdd hM (w ⟨eligBase m n L δ a + blk.val, by
            -- Will be proved simultaneously below
            have := blk.isLt
            have hbound : eligBase m n L δ a + (2 * L + 1) < B := by
              unfold eligBase
              have haL := helig.1
              have hsum_m : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
                rw [← add_mul]; congr 1; omega
              rcases helig.2.2 with h1 | h1 | h1
              · rw [if_pos h1.1]; dsimp only
                have hQ : (n - δ + (a - L) * m) / m * m + (n - δ + (a - L) * m) % m = n - δ + (a - L) * m :=
                  Nat.div_add_mod' _ _
                have hQpos : 1 ≤ (n - δ + (a - L) * m) / m := Nat.div_pos h1.2.1 hm
                split_ifs with hr
                · have : ((n - δ + (a - L) * m) / m + (2 * L + 1)) * m ≤ B * m := by
                    rw [add_mul]; omega
                  have := Nat.le_of_mul_le_mul_right this hm; omega
                · have : ((n - δ + (a - L) * m) / m + (2 * L + 1)) * m < B * m := by
                    rw [add_mul]; omega
                  exact Nat.lt_of_mul_lt_mul_right this
              · rw [if_neg (by omega), if_pos ⟨h1.1, by omega⟩]; dsimp only
                have hQ : ((a - L) * m - δ) / m * m + ((a - L) * m - δ) % m = (a - L) * m - δ :=
                  Nat.div_add_mod' _ _
                have hQpos : 1 ≤ ((a - L) * m - δ) / m := Nat.div_pos (by omega) hm
                split_ifs with hr
                · have : (((a - L) * m - δ) / m + (2 * L + 1)) * m ≤ B * m := by
                    rw [add_mul]; omega
                  have := Nat.le_of_mul_le_mul_right this hm; omega
                · have : (((a - L) * m - δ) / m + (2 * L + 1)) * m < B * m := by
                    rw [add_mul]; omega
                  exact Nat.lt_of_mul_lt_mul_right this
              · rw [if_neg (by omega), if_neg (by omega)]; dsimp only
                have hQ : ((a - L) * m - δ - n) / m * m + ((a - L) * m - δ - n) % m = (a - L) * m - δ - n :=
                  Nat.div_add_mod' _ _
                have hQpos : 1 ≤ ((a - L) * m - δ - n) / m := Nat.div_pos (by omega) hm
                split_ifs with hr
                · have : (((a - L) * m - δ - n) / m + (2 * L + 1)) * m ≤ B * m := by
                    rw [add_mul]; omega
                  have := Nat.le_of_mul_le_mul_right this hm; omega
                · have : (((a - L) * m - δ - n) / m + (2 * L + 1)) * m < B * m := by
                    rw [add_mul]; omega
                  exact Nat.lt_of_mul_lt_mul_right this
            omega⟩)
            (z ⟨eligBase m n L δ a + blk.val, by
              have := blk.isLt
              have hbound : eligBase m n L δ a + (2 * L + 1) < B := by
                unfold eligBase
                have haL := helig.1
                have hsum_m : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
                  rw [← add_mul]; congr 1; omega
                rcases helig.2.2 with h1 | h1 | h1
                · rw [if_pos h1.1]; dsimp only
                  have hQ : (n - δ + (a - L) * m) / m * m + (n - δ + (a - L) * m) % m = n - δ + (a - L) * m :=
                    Nat.div_add_mod' _ _
                  have hQpos : 1 ≤ (n - δ + (a - L) * m) / m := Nat.div_pos h1.2.1 hm
                  split_ifs with hr
                  · have := Nat.le_of_mul_le_mul_right (show ((n - δ + (a - L) * m) / m + (2 * L + 1)) * m ≤ B * m by rw [add_mul]; omega) hm; omega
                  · exact Nat.lt_of_mul_lt_mul_right (show ((n - δ + (a - L) * m) / m + (2 * L + 1)) * m < B * m by rw [add_mul]; omega)
                · rw [if_neg (by omega), if_pos ⟨h1.1, by omega⟩]; dsimp only
                  have hQ : ((a - L) * m - δ) / m * m + ((a - L) * m - δ) % m = (a - L) * m - δ :=
                    Nat.div_add_mod' _ _
                  have hQpos : 1 ≤ ((a - L) * m - δ) / m := Nat.div_pos (by omega) hm
                  split_ifs with hr
                  · have := Nat.le_of_mul_le_mul_right (show (((a - L) * m - δ) / m + (2 * L + 1)) * m ≤ B * m by rw [add_mul]; omega) hm; omega
                  · exact Nat.lt_of_mul_lt_mul_right (show (((a - L) * m - δ) / m + (2 * L + 1)) * m < B * m by rw [add_mul]; omega)
                · rw [if_neg (by omega), if_neg (by omega)]; dsimp only
                  have hQ : ((a - L) * m - δ - n) / m * m + ((a - L) * m - δ - n) % m = (a - L) * m - δ - n :=
                    Nat.div_add_mod' _ _
                  have hQpos : 1 ≤ ((a - L) * m - δ - n) / m := Nat.div_pos (by omega) hm
                  split_ifs with hr
                  · have := Nat.le_of_mul_le_mul_right (show (((a - L) * m - δ - n) / m + (2 * L + 1)) * m ≤ B * m by rw [add_mul]; omega) hm; omega
                  · exact Nat.lt_of_mul_lt_mul_right (show (((a - L) * m - δ - n) / m + (2 * L + 1)) * m < B * m by rw [add_mul]; omega)
              omega⟩))
        (eligRes hm n L δ a) t) := by
  have haL := helig.1
  have hsum_m : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
    rw [← add_mul]; congr 1; omega
  have hstep : ∀ N_start : ℕ, m ≤ N_start → N_start + (2 * L + 1) * m ≤ B * m →
      (let base := if N_start % m = 0 then N_start / m - 1 else N_start / m
       let r_fk : Fin m := if h0 : N_start % m = 0 then ⟨0, hm⟩ else ⟨m - N_start % m, by have := Nat.mod_lt N_start hm; omega⟩
       base + (2 * L + 1) < B ∧
       ∀ t : Fin ((2 * L + 1) * m),
         (N_start + t.val) / m = base + (t.val + (m - r_fk.val)) / m ∧
         (N_start + t.val) % m = (t.val + (m - r_fk.val)) % m) := by
    intro N_start hNm hNB
    have hQR : N_start = (N_start / m) * m + N_start % m := (Nat.div_add_mod' N_start m).symm
    have hRlt : N_start % m < m := Nat.mod_lt N_start hm
    have hQpos : 1 ≤ N_start / m := Nat.div_pos hNm hm
    by_cases h0 : N_start % m = 0
    · dsimp only; rw [if_pos h0, dif_pos h0]
      refine ⟨?_, fun t => ?_⟩
      · have := Nat.le_of_mul_le_mul_right (show (N_start / m + (2 * L + 1)) * m ≤ B * m by rw [add_mul]; omega) hm
        omega
      · have hNt : N_start + t.val = (N_start / m - 1) * m + (t.val + m) := by
          have : (N_start / m - 1) * m + m = (N_start / m) * m := by rw [← Nat.succ_mul]; congr 1; omega
          omega
        refine ⟨?_, ?_⟩
        · rw [hNt, mul_comm _ m, Nat.mul_add_div hm]; simp [add_comm]
        · rw [hNt, mul_comm _ m, Nat.mul_add_mod]; simp
    · dsimp only; rw [if_neg h0, dif_neg h0]
      refine ⟨?_, fun t => ?_⟩
      · exact Nat.lt_of_mul_lt_mul_right (show (N_start / m + (2 * L + 1)) * m < B * m by rw [add_mul]; omega)
      · have hNt : N_start + t.val = (N_start / m) * m + (t.val + (m - (m - N_start % m))) := by
          have : m - (m - N_start % m) = N_start % m := by omega
          rw [this]; omega
        refine ⟨?_, ?_⟩
        · rw [hNt, mul_comm _ m, Nat.mul_add_div hm]
        · rw [hNt, mul_comm _ m, Nat.mul_add_mod]
  rcases helig.2.2 with h1 | h1 | h1
  · have ⟨hb, hs⟩ := hstep (n - δ + (a - L) * m) h1.2.1 (by omega)
    refine ⟨by unfold eligBase; rw [if_pos h1.1]; exact hb, fun t => ?_⟩
    have ht1 : (a - L) * m + t.val < δ := by have := t.isLt; omega
    have hltBm : n - δ + ((a - L) * m + t.val) < B * m := by have := t.isLt; omega
    dsimp only; unfold eligBlock eligBase eligRes
    simp only [h1.1, ↓reduceIte, shiftedSym, ht1, ↓reduceDIte, shiftedLongEnc, hltBm, fkWindowSym]
    have hidx : n - δ + ((a - L) * m + t.val) = (n - δ + (a - L) * m) + t.val := by omega
    obtain ⟨hdiv, hmod⟩ := hs t
    simp only [hidx, hdiv, hmod]
  · have ⟨hb, hs⟩ := hstep ((a - L) * m - δ) (by omega) (by omega)
    have hnot1 : ¬ (a + L + 1) * m ≤ δ := by omega
    have h1_le_n : (a + L + 1) * m ≤ δ + n := by omega
    refine ⟨by unfold eligBase; rw [if_neg hnot1, if_pos ⟨h1.1, h1_le_n⟩]; exact hb, fun t => ?_⟩
    have ht1 : ¬ (a - L) * m + t.val < δ := by omega
    have ht2 : (a - L) * m + t.val < δ + n := by have := t.isLt; omega
    have hltBm : (a - L) * m + t.val - δ < B * m := by have := t.isLt; omega
    dsimp only; unfold eligBlock eligBase eligRes
    simp only [hnot1, h1.1, h1_le_n, and_self, ↓reduceIte, shiftedSym, ht1, ht2, ↓reduceDIte, shiftedLongEnc, hltBm, fkWindowSym]
    have hidx : (a - L) * m + t.val - δ = ((a - L) * m - δ) + t.val := by omega
    obtain ⟨hdiv, hmod⟩ := hs t
    simp only [hidx, hdiv, hmod]
  · have ⟨hb, hs⟩ := hstep ((a - L) * m - δ - n) (by omega) (by omega)
    have hnot1 : ¬ (a + L + 1) * m ≤ δ := by omega
    have hnot2 : ¬ (δ + m ≤ (a - L) * m ∧ (a + L + 1) * m ≤ δ + n) := by omega
    refine ⟨by unfold eligBase; rw [if_neg hnot1, if_neg hnot2]; exact hb, fun t => ?_⟩
    have ht1 : ¬ (a - L) * m + t.val < δ := by omega
    have ht2 : ¬ (a - L) * m + t.val < δ + n := by omega
    have hltBm : (a - L) * m + t.val - δ - n < B * m := by have := t.isLt; omega
    dsimp only; unfold eligBlock eligBase eligRes
    simp only [hnot1, hnot2, ↓reduceIte, shiftedSym, ht1, ht2, ↓reduceDIte, shiftedLongEnc, hltBm, fkWindowSym]
    have hidx : (a - L) * m + t.val - δ - n = ((a - L) * m - δ - n) + t.val := by omega
    obtain ⟨hdiv, hmod⟩ := hs t
    simp only [hidx, hdiv, hmod]

/-! ### 3. Union Bound Over All Delays Selecting a Single Deterministic Shift Vector -/

/-- Helper: given `C : Finset α` with `M' ≤ C.card`, extract an injective map `Fin M' → α`
    whose image lies in `C`. -/
lemma exists_inj_from_finset {α : Type*} {C : Finset α} {M' : ℕ} (hM' : M' ≤ C.card) :
    ∃ f : Fin M' → α, Function.Injective f ∧ ∀ m, f m ∈ C := by
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  refine ⟨fun m => (e ⟨m.val, lt_of_lt_of_le m.isLt hM'⟩).val, ?_, fun m => (e _).property⟩
  intro a b hab
  have := e.injective (Subtype.ext hab)
  exact Fin.ext (congrArg (Fin.val (n := C.card)) this)

set_option maxHeartbeats 800000 in
/-- Core single-blocklength shift-selection theorem: given a short Farkas–Kói code of length `m`
    with error `≤ ξ`, prefixed GV outer codebooks `C₁, C₂`, and parameters satisfying the finite
    exponential-tail inequalities, there exists a deterministic shift vector `(z₁, z₂)` such that
    the concatenated long-block code achieves `asyncMacBlockError ≤ ε` simultaneously for ALL
    delays `d₁, d₂ ≤ d`. -/
theorem exists_good_shift_code (hmc : McDiarmid1989Input)
    (W : MACChannel X₁ X₂ Y) (x₁₀ : X₁) (x₂₀ : X₂)
    {B m n d L M₁ M₂ M₁' M₂' h t_err : ℕ}
    (hm : 0 < m) (hL : 1 ≤ L) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₁' : 0 < M₁') (hM₂' : 0 < M₂')
    (hd : d < n) (hBm : B * m ≤ n) (hnBm : n < (B + 1) * m) (hB : 2 * L + 4 ≤ B) (hhB : h ≤ B)
    (hh_nd : h ≤ (n - d) / m)
    (h12L : 12 * (12 * L + 36) ≤ h)
    (enc₁ : Fin M₁ → Fin m → X₁) (enc₂ : Fin M₂ → Fin m → X₂)
    (dec : (Fin ((2 * L + 1) * m) → Y) → Fin M₁ × Fin M₂)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hfk : ∀ r₁ r₂ : Fin m, fkWindowAvgError W hm enc₁ enc₂ dec r₁ r₂ ≤ ξ)
    (C₁ : Fin M₁' → Fin B → Fin M₁) (C₂ : Fin M₂' → Fin B → Fin M₂)
    (hM₁_ge2 : M₁' ≠ 1 → 2 ≤ M₁) (hM₂_ge2 : M₂' ≠ 1 → 2 ≤ M₂)
    (hpref₁ : M₁' ≠ 1 → ∀ m : Fin M₁', ∀ k : Fin B, k.val < h → C₁ m k = ⟨0, hM₁⟩)
    (hpref₂ : M₂' ≠ 1 → ∀ m : Fin M₂', ∀ k : Fin B, k.val < h → C₂ m k = ⟨0, hM₂⟩)
    (hpack₁ : M₁' ≠ 1 → ∀ m m' : Fin M₁', m ≠ m' → 2 * t_err < hammingDist (C₁ m) (C₁ m'))
    (hpack₂ : M₂' ≠ 1 → ∀ m m' : Fin M₂', m ≠ m' → 2 * t_err < hammingDist (C₂ m) (C₂ m'))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    -- Error threshold `E_thresh` such that `E_cnt < E_thresh` implies both `6*(12L+36+E_cnt) < h` and `12L+36+E_cnt ≤ t_err`
    {E_thresh : ℝ} (hEth_pos : 0 < E_thresh)
    (hEth_h : 6 * ((12 * L + 36 : ℝ) + E_thresh) ≤ (h : ℝ))
    (hEth_t : (12 * L + 36 : ℝ) + E_thresh ≤ (t_err : ℝ))
    -- Markov inequality bound: `((2 B + 4) ξ + η B) / E_thresh ≤ ε / 2`
    (hmarkov : ((2 * (B : ℝ) + 4) * ξ + η * (B : ℝ)) / E_thresh ≤ ε / 2)
    -- Union bound over all `(d + 1)²` delay pairs `< 1`
    (hunion :
      ((d + 1 : ℝ) ^ 2) * (
        Real.exp (-2 * (η * (B : ℝ)) ^ 2 / (2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2))) +
        2 * (4 / ε) * ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) < 1) :
    ∃ (z₁ : Fin B → Fin M₁) (z₂ : Fin B → Fin M₂),
      ∀ (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d),
        asyncMacBlockError W hd
          (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) z₁)
          (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) z₂)
          (longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ z₁ z₂)
          d₁ d₂ hd₁ hd₂ ≤ ε := by
  classical
  let P := shiftProdDist (B := B) hM₁ hM₂
  have hBpos : 0 < B := by omega
  have hBpos_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hBpos
  -- Eligible nominal times for `(d₁, d₂)`
  let Elig : ℕ → ℕ → Finset ℕ := fun d₁ d₂ =>
    (Finset.range ((n + d) / m + 1)).filter (fun a =>
      isUserElig B m n d L d₁ a ∧ isUserElig B m n d L d₂ a)
  have hElig_card : ∀ d₁ d₂, (Elig d₁ d₂).card ≤ 2 * B + 4 := fun d₁ d₂ => by
    have hnd : (n + d) / m < 2 * B + 2 := by
      have h1 : n + d < (2 * B + 2) * m := by
        have : (2 * B + 2) * m = 2 * ((B + 1) * m) := by ring
        omega
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    calc (Elig d₁ d₂).card ≤ (Finset.range ((n + d) / m + 1)).card := Finset.card_filter_le _ _
      _ = (n + d) / m + 1 := Finset.card_range _
      _ ≤ 2 * B + 4 := by omega
  -- Helper: extract center short-block index and outer symbol for user `i` at eligible `a`
  let msgTriple1 := Fin M₁' × Fin M₁' × Fin M₁'
  let msgTriple2 := Fin M₂' × Fin M₂' × Fin M₂'
  let pickC1 : msgTriple1 → Fin 3 → Fin B → Fin M₁ := fun m w =>
    match w with | ⟨0, _⟩ => C₁ m.1 | ⟨1, _⟩ => C₁ m.2.1 | ⟨2, _⟩ => C₁ m.2.2
  let pickC2 : msgTriple2 → Fin 3 → Fin B → Fin M₂ := fun m w =>
    match w with | ⟨0, _⟩ => C₂ m.1 | ⟨1, _⟩ => C₂ m.2.1 | ⟨2, _⟩ => C₂ m.2.2
  let centerIdx : ℕ → ℕ → Fin B := fun δ a =>
    let idx := eligBase m n L δ a + L + 1
    if hlt : idx < B then ⟨idx, hlt⟩ else ⟨0, hBpos⟩
  let trueLab1 : (∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) → msgTriple1 → ℕ → ℕ → Fin M₁ :=
    fun z m₁ d₁ a =>
      let j := centerIdx d₁ a
      shiftAdd hM₁ (pickC1 m₁ (eligBlock m n L d₁ a) j) (shiftZ1 z j)
  let trueLab2 : (∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) → msgTriple2 → ℕ → ℕ → Fin M₂ :=
    fun z m₂ d₂ a =>
      let j := centerIdx d₂ a
      shiftAdd hM₂ (pickC2 m₂ (eligBlock m n L d₂ a) j) (shiftZ2 z j)
  let hatDec : (Fin (n + d) → Y) → ℕ → Fin M₁ × Fin M₂ := fun y a =>
    if ha : L ≤ a ∧ (a + L + 1) * m ≤ n + d then
      dec (fun t : Fin ((2 * L + 1) * m) =>
        y ⟨(a - L) * m + t.val, by
          have := ha.1; have := ha.2; have := t.isLt
          have h1 : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
            rw [← add_mul]; congr 1; omega
          omega⟩)
    else (⟨0, hM₁⟩, ⟨0, hM₂⟩)
  -- For fixed `z, d₁, d₂`, expected number of short-decoder errors on `Elig d₁ d₂`
  let errSum : (∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) → (d₁ d₂ : ℕ) → d₁ ≤ d → d₂ ≤ d → ℝ :=
    fun z d₁ d₂ hd₁ hd₂ =>
      ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ m₁ : msgTriple1, ∑ m₂ : msgTriple2,
          ∑ a ∈ Elig d₁ d₂,
            ∑ y : Fin (n + d) → Y,
              (W.power (n + d)).trans
                (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z))
                             m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                           shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z))
                             m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i)) y *
                (if hatDec y a ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a) then (1 : ℝ) else 0)
  -- False-marker probability (averaged over `m₁, m₂`) for user 1 and user 2
  let falseProb1 : (∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) → ℕ → ℕ → ℝ :=
    fun z d₁ d₂ =>
      if M₁' = 1 then 0 else
      ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ m₁ : msgTriple1, ∑ _m₂ : msgTriple2,
          ∑ a : Fin (d / m + 1),
            if a.val ≠ d₁ / m ∧
               3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                 a.val + k.val ∈ Elig d₁ d₂ ∧
                 trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
            then (1 : ℝ) else 0
  let falseProb2 : (∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) → ℕ → ℕ → ℝ :=
    fun z d₁ d₂ =>
      if M₂' = 1 then 0 else
      ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ _m₁ : msgTriple1, ∑ m₂ : msgTriple2,
          ∑ a : Fin (d / m + 1),
            if a.val ≠ d₂ / m ∧
               3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                 a.val + k.val ∈ Elig d₁ d₂ ∧
                 trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
            then (1 : ℝ) else 0
  -- Bound 1: For every `(d₁, d₂)`, `Pr_z[errSum z d₁ d₂ ≥ (2B + 4) ξ + η B] ≤ exp(-2(ηB)² / (2B (6L+6)²))`
  have herr_tail : ∀ (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d),
      @distProb _ _ P (fun z => (2 * (B : ℝ) + 4) * ξ + η * (B : ℝ) ≤ errSum z d₁ d₂ hd₁ hd₂)
        (Classical.decPred _) ≤
        Real.exp (-2 * (η * (B : ℝ)) ^ 2 / (2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2))) := by
    intro d₁ d₂ hd₁ hd₂
    -- (a) Expectation of `errSum` over `P` is `≤ (2 B + 4) * ξ`
    have hE_err : distExpect P (fun z => errSum z d₁ d₂ hd₁ hd₂) ≤ (2 * (B : ℝ) + 4) * ξ := by
      have hterm : ∀ (m₁ : msgTriple1) (m₂ : msgTriple2) (a : ℕ), a ∈ Elig d₁ d₂ →
          distExpect P (fun z =>
            ∑ y : Fin (n + d) → Y,
              (W.power (n + d)).trans
                (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z))
                             m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                           shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z))
                             m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i)) y *
                (if hatDec y a ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a) then (1 : ℝ) else 0)) ≤ ξ := by
        intro m₁ m₂ a ha
        have ⟨he1, he2⟩ := (Finset.mem_filter.mp ha).2
        have hwin_ok : L ≤ a ∧ (a + L + 1) * m ≤ n + d := ⟨he1.1, he1.2.1⟩
        have hstart_le : (a - L) * m + (2 * L + 1) * m ≤ n + d := by
          have : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
            rw [← add_mul]; congr 1; have := he1.1; omega
          have := he1.2.1; omega
        -- Marginalize `W.power (n + d)` onto `[(a-L)*m, (a+L+1)*m)` and substitute `shiftedSym_eq_fkWindowSym_explicit`!
        have hbase1 : eligBase m n L d₁ a + (2 * L + 1) < B :=
          (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀ (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2)
            (fun _ => ⟨0, hM₁⟩) hd₁ he1).1
        have hbase2 : eligBase m n L d₂ a + (2 * L + 1) < B :=
          (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀ (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2)
            (fun _ => ⟨0, hM₂⟩) hd₂ he2).1
        have hsub_eq : ∀ z : ∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i,
            (∑ y : Fin (n + d) → Y,
              (W.power (n + d)).trans
                (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z))
                             m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                           shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z))
                             m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i)) y *
                (if hatDec y a ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a) then (1 : ℝ) else 0)) =
            ∑ y' : Fin ((2 * L + 1) * m) → Y,
              (W.power ((2 * L + 1) * m)).trans
                (fun t => (fkWindowSym hm enc₁ (fun blk => shiftAdd hM₁
                              (pickC1 m₁ (eligBlock m n L d₁ a) ⟨eligBase m n L d₁ a + blk.val, by have := blk.isLt; omega⟩)
                              (shiftZ1 z ⟨eligBase m n L d₁ a + blk.val, by have := blk.isLt; omega⟩))
                              (eligRes hm n L d₁ a) t,
                           fkWindowSym hm enc₂ (fun blk => shiftAdd hM₂
                              (pickC2 m₂ (eligBlock m n L d₂ a) ⟨eligBase m n L d₂ a + blk.val, by have := blk.isLt; omega⟩)
                              (shiftZ2 z ⟨eligBase m n L d₂ a + blk.val, by have := blk.isLt; omega⟩))
                              (eligRes hm n L d₂ a) t)) y' *
              (if dec y' ≠ (shiftAdd hM₁ (pickC1 m₁ (eligBlock m n L d₁ a) ⟨eligBase m n L d₁ a + (L + 1), by omega⟩)
                              (shiftZ1 z ⟨eligBase m n L d₁ a + (L + 1), by omega⟩),
                            shiftAdd hM₂ (pickC2 m₂ (eligBlock m n L d₂ a) ⟨eligBase m n L d₂ a + (L + 1), by omega⟩)
                              (shiftZ2 z ⟨eligBase m n L d₂ a + (L + 1), by omega⟩)) then (1 : ℝ) else 0) := fun z => by
          have hm1 := shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
            (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z) hd₁ he1
          have hm2 := shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
            (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 z) hd₂ he2
          have hmarg := mac_power_subwindow_sum W ((a - L) * m) hstart_le
            (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z))
                         m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                       shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z))
                         m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i))
            (fun y' => if dec y' ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a) then (1 : ℝ) else 0)
          have hhat_eq : ∀ y : Fin (n + d) → Y,
              hatDec y a = dec (fun t : Fin ((2 * L + 1) * m) =>
                y ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩) := fun y => by
            dsimp only [hatDec]; rw [dif_pos hwin_ok]
          simp_rw [hhat_eq]
          rw [hmarg]
          have hlab1 : trueLab1 z m₁ d₁ a =
              shiftAdd hM₁ (pickC1 m₁ (eligBlock m n L d₁ a) ⟨eligBase m n L d₁ a + (L + 1), by omega⟩)
                (shiftZ1 z ⟨eligBase m n L d₁ a + (L + 1), by omega⟩) := by
            dsimp only [trueLab1, centerIdx]
            have hlt : eligBase m n L d₁ a + L + 1 < B := by omega
            rw [dif_pos hlt]; congr 1
          have hlab2 : trueLab2 z m₂ d₂ a =
              shiftAdd hM₂ (pickC2 m₂ (eligBlock m n L d₂ a) ⟨eligBase m n L d₂ a + (L + 1), by omega⟩)
                (shiftZ2 z ⟨eligBase m n L d₂ a + (L + 1), by omega⟩) := by
            dsimp only [trueLab2, centerIdx]
            have hlt : eligBase m n L d₂ a + L + 1 < B := by omega
            rw [dif_pos hlt]; congr 1
          rw [hlab1, hlab2]
          refine Finset.sum_congr rfl fun y' _ => ?_
          congr 2
          funext t
          apply Prod.ext
          · -- Match `shiftedSym` for user 1 with `hm1.2 t`
            have h1 := hm1.2 t
            dsimp only at h1
            have hsw : shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z))
                m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩ =
              shiftedSym hd (fun idx : Fin 3 => shiftedLongEnc hm hM₁ enc₁ x₁₀ (match idx with
                  | ⟨0, _⟩ => C₁ m₁.1 | ⟨1, _⟩ => C₁ m₁.2.1 | ⟨2, _⟩ => C₁ m₁.2.2) (shiftZ1 z))
                ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ d₁ hd₁ ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩ := by
              unfold shiftedSym; split_ifs <;> rfl
            rw [hsw, h1]
          · have h2 := hm2.2 t
            dsimp only at h2
            have hsw : shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z))
                m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩ =
              shiftedSym hd (fun idx : Fin 3 => shiftedLongEnc hm hM₂ enc₂ x₂₀ (match idx with
                  | ⟨0, _⟩ => C₂ m₂.1 | ⟨1, _⟩ => C₂ m₂.2.1 | ⟨2, _⟩ => C₂ m₂.2.2) (shiftZ2 z))
                ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ d₂ hd₂ ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩ := by
              unfold shiftedSym; split_ifs <;> rfl
            rw [hsw, h2]
        simp_rw [hsub_eq]
        rw [avg_shift_slice_eq hM₁ hM₂ (eligBase m n L d₁ a) (eligBase m n L d₂ a) hbase1 hbase2
          (pickC1 m₁ (eligBlock m n L d₁ a)) (pickC2 m₂ (eligBlock m n L d₂ a))
          (fun m₁s m₂s => ∑ y' : Fin ((2 * L + 1) * m) → Y,
            (W.power ((2 * L + 1) * m)).trans
              (fun t => (fkWindowSym hm enc₁ m₁s (eligRes hm n L d₁ a) t,
                         fkWindowSym hm enc₂ m₂s (eligRes hm n L d₂ a) t)) y' *
            (if dec y' ≠ (m₁s ⟨L + 1, by omega⟩, m₂s ⟨L + 1, by omega⟩) then (1 : ℝ) else 0))]
        have hfk_eq : (1 / (((M₁ * M₂ : ℕ) ^ (2 * L + 2) : ℕ) : ℝ)) *
            ∑ m₁s : Fin (2 * L + 2) → Fin M₁, ∑ m₂s : Fin (2 * L + 2) → Fin M₂,
              ∑ y' : Fin ((2 * L + 1) * m) → Y,
                (W.power ((2 * L + 1) * m)).trans
                  (fun t => (fkWindowSym hm enc₁ m₁s (eligRes hm n L d₁ a) t,
                             fkWindowSym hm enc₂ m₂s (eligRes hm n L d₂ a) t)) y' *
                (if dec y' ≠ (m₁s ⟨L + 1, by omega⟩, m₂s ⟨L + 1, by omega⟩) then (1 : ℝ) else 0) =
            fkWindowAvgError W hm enc₁ enc₂ dec (eligRes hm n L d₁ a) (eligRes hm n L d₂ a) := by
          unfold fkWindowAvgError
          have hne0 : ¬ (M₁ = 0 ∨ M₂ = 0) := by omega
          rw [if_neg hne0]
          congr 1; refine Finset.sum_congr rfl fun m₁s _ => Finset.sum_congr rfl fun m₂s _ =>
            Finset.sum_congr rfl fun y' _ => by split_ifs <;> ring
        rw [hfk_eq]
        exact hfk (eligRes hm n L d₁ a) (eligRes hm n L d₂ a)
      -- Average `hterm` over `m₁, m₂` and sum over `a ∈ Elig d₁ d₂`
      unfold distExpect
      have hswap : ∑ z, P.pmf z * errSum z d₁ d₂ hd₁ hd₂ =
          ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
            ∑ m₁ : msgTriple1, ∑ m₂ : msgTriple2, ∑ a ∈ Elig d₁ d₂,
              distExpect P (fun z =>
                ∑ y : Fin (n + d) → Y,
                  (W.power (n + d)).trans
                    (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z))
                                 m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                               shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z))
                                 m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i)) y *
                    (if hatDec y a ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a) then (1 : ℝ) else 0)) := by
        dsimp only [errSum, distExpect]
        simp_rw [← mul_assoc, mul_comm (P.pmf _) (1 / _), mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.sum_comm]
      rw [hswap]
      have hcard_m : ((Fintype.card msgTriple1 * Fintype.card msgTriple2 : ℕ) : ℝ) =
          (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) := by
        simp only [msgTriple1, msgTriple2, Fintype.card_prod, Fintype.card_fin]
        push_cast; ring
      have hden_pos : (0 : ℝ) < (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) := by positivity
      calc ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
              ∑ m₁ : msgTriple1, ∑ m₂ : msgTriple2, ∑ a ∈ Elig d₁ d₂, _
          ≤ ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
              ∑ _m₁ : msgTriple1, ∑ _m₂ : msgTriple2, ∑ _a ∈ Elig d₁ d₂, ξ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ =>
              Finset.sum_le_sum fun a ha => hterm m₁ m₂ a ha
        _ = ((Elig d₁ d₂).card : ℝ) * ξ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (Fintype.card msgTriple1 : ℝ) * ((Fintype.card msgTriple2 : ℝ) * ((Elig d₁ d₂).card * ξ)) =
                (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) * (((Elig d₁ d₂).card : ℝ) * ξ) := by
              rw [← hcard_m]; push_cast; ring
            rw [this]; field_simp
        _ ≤ (2 * (B : ℝ) + 4) * ξ := by
            apply mul_le_mul_of_nonneg_right _ hξ0
            exact_mod_cast hElig_card d₁ d₂
    -- (b) Bounded differences `|errSum z - errSum z'| ≤ 6 * L + 6` when `z, z'` differ only at `idx`
    have hdiff_err : ∀ (idx : Fin (B + B)) (z z' : ∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i),
        (∀ j ≠ idx, z j = z' j) →
        |errSum z d₁ d₂ hd₁ hd₂ - errSum z' d₁ d₂ hd₁ hd₂| ≤ (6 * L + 6 : ℝ) := by
      intro idx z z' hagree
      -- For any `a ∈ Elig d₁ d₂`, the inner sum over `y` is in `[0, 1]` and depends ONLY on
      -- `z₁[base₁..base₁+2L+1]` and `z₂[base₂..base₂+2L+1]`!
      let termVal : (∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) → msgTriple1 → msgTriple2 → ℕ → ℝ :=
        fun u m₁ m₂ a =>
          ∑ y : Fin (n + d) → Y,
            (W.power (n + d)).trans
              (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 u))
                           m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                         shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 u))
                           m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i)) y *
              (if hatDec y a ≠ (trueLab1 u m₁ d₁ a, trueLab2 u m₂ d₂ a) then (1 : ℝ) else 0)
      have hterm_mem : ∀ u m₁ m₂ a, 0 ≤ termVal u m₁ m₂ a ∧ termVal u m₁ m₂ a ≤ 1 := fun u m₁ m₂ a => by
        constructor
        · exact Finset.sum_nonneg fun y _ => mul_nonneg ((W.power (n + d)).nonneg _ _) (by split_ifs <;> norm_num)
        · calc termVal u m₁ m₂ a ≤ ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans _ y * 1 :=
                Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ((W.power (n + d)).nonneg _ _)
            _ = 1 := by simp [(W.power (n + d)).sum_one]
      -- Identify the affected set `Aff ⊆ Elig d₁ d₂` of size `≤ 6 * L + 6`
      let Aff : Finset ℕ :=
        if hlt : idx.val < B then
          (Elig d₁ d₂).filter (fun a => eligBase m n L d₁ a ≤ idx.val ∧ idx.val < eligBase m n L d₁ a + (2 * L + 2))
        else
          (Elig d₁ d₂).filter (fun a => eligBase m n L d₂ a ≤ idx.val - B ∧ idx.val - B < eligBase m n L d₂ a + (2 * L + 2))
      have hAff_card : Aff.card ≤ 6 * L + 6 := by
        dsimp only [Aff]; split_ifs with hlt
        · exact card_eligBase_covering_le hm hBm (Elig d₁ d₂) (fun a ha => (Finset.mem_filter.mp ha).2.1) idx.val
        · exact card_eligBase_covering_le hm hBm (Elig d₁ d₂) (fun a ha => (Finset.mem_filter.mp ha).2.2) (idx.val - B)
      have hterm_eq : ∀ m₁ m₂ a, a ∈ Elig d₁ d₂ → a ∉ Aff → termVal z m₁ m₂ a = termVal z' m₁ m₂ a := by
        intro m₁ m₂ a ha hnot
        have ⟨he1, he2⟩ := (Finset.mem_filter.mp ha).2
        have hstart_le : (a - L) * m + (2 * L + 1) * m ≤ n + d := by
          have : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
            rw [← add_mul]; congr 1; have := he1.1; omega
          have := he1.2.1; omega
        -- Both `termVal z` and `termVal z'` marginalize to `W.power ((2L+1)m)` with `fkWindowSym`
        -- depending ONLY on `z₁[base₁..base₁+2L+1]` and `z₂[base₂..base₂+2L+1]`!
        have hz1_eq : ∀ blk : Fin (2 * L + 2),
            shiftZ1 z ⟨eligBase m n L d₁ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z) hd₁ he1).1
              have := blk.isLt; omega⟩ =
            shiftZ1 z' ⟨eligBase m n L d₁ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z) hd₁ he1).1
              have := blk.isLt; omega⟩ := fun blk => by
          unfold shiftZ1; congr 1
          apply hagree
          intro heq
          have hval : eligBase m n L d₁ a + blk.val = idx.val := congrArg Fin.val heq
          have hltB : idx.val < B := by
            have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
              (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z) hd₁ he1).1
            have := blk.isLt; omega
          apply hnot; dsimp only [Aff]; rw [dif_pos hltB]
          exact Finset.mem_filter.mpr ⟨ha, by omega, by have := blk.isLt; omega⟩
        have hz2_eq : ∀ blk : Fin (2 * L + 2),
            shiftZ2 z ⟨eligBase m n L d₂ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 z) hd₂ he2).1
              have := blk.isLt; omega⟩ =
            shiftZ2 z' ⟨eligBase m n L d₂ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 z) hd₂ he2).1
              have := blk.isLt; omega⟩ := fun blk => by
          unfold shiftZ2; congr 1
          apply hagree
          intro heq
          have hval : B + (eligBase m n L d₂ a + blk.val) = idx.val := congrArg Fin.val heq
          have hgeB : ¬ idx.val < B := by omega
          apply hnot; dsimp only [Aff]; rw [dif_neg hgeB]
          exact Finset.mem_filter.mpr ⟨ha, by omega, by have := blk.isLt; omega⟩
        -- Rewrite both sides via `mac_power_subwindow_sum` + `shiftedSym_eq_fkWindowSym_explicit`
        have hrew : ∀ u : ∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i,
            termVal u m₁ m₂ a =
            ∑ y' : Fin ((2 * L + 1) * m) → Y,
              (W.power ((2 * L + 1) * m)).trans
                (fun t => (fkWindowSym hm enc₁ (fun blk => shiftAdd hM₁
                              (pickC1 m₁ (eligBlock m n L d₁ a) ⟨eligBase m n L d₁ a + blk.val, by
                                have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                                  (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 u) hd₁ he1).1
                                have := blk.isLt; omega⟩)
                              (shiftZ1 u ⟨eligBase m n L d₁ a + blk.val, by
                                have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                                  (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 u) hd₁ he1).1
                                have := blk.isLt; omega⟩))
                              (eligRes hm n L d₁ a) t,
                           fkWindowSym hm enc₂ (fun blk => shiftAdd hM₂
                              (pickC2 m₂ (eligBlock m n L d₂ a) ⟨eligBase m n L d₂ a + blk.val, by
                                have := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                                  (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 u) hd₂ he2).1
                                have := blk.isLt; omega⟩)
                              (shiftZ2 u ⟨eligBase m n L d₂ a + blk.val, by
                                have := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                                  (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 u) hd₂ he2).1
                                have := blk.isLt; omega⟩))
                              (eligRes hm n L d₂ a) t)) y' *
              (if dec y' ≠ (trueLab1 u m₁ d₁ a, trueLab2 u m₂ d₂ a) then (1 : ℝ) else 0) := fun u => by
          dsimp only [termVal]
          have hhat_eq : ∀ y : Fin (n + d) → Y,
              hatDec y a = dec (fun t : Fin ((2 * L + 1) * m) =>
                y ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩) := fun y => by
            dsimp only [hatDec]; rw [dif_pos ⟨he1.1, he1.2.1⟩]
          simp_rw [hhat_eq]
          rw [mac_power_subwindow_sum W ((a - L) * m) hstart_le _
            (fun y' => if dec y' ≠ (trueLab1 u m₁ d₁ a, trueLab2 u m₂ d₂ a) then (1 : ℝ) else 0)]
          have hm1 := shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
            (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 u) hd₁ he1
          have hm2 := shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
            (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 u) hd₂ he2
          refine Finset.sum_congr rfl fun y' _ => ?_
          congr 2; funext t; apply Prod.ext
          · have h1 := hm1.2 t; dsimp only at h1
            have hsw : shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 u))
                m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩ =
              shiftedSym hd (fun idx : Fin 3 => shiftedLongEnc hm hM₁ enc₁ x₁₀ (match idx with
                  | ⟨0, _⟩ => C₁ m₁.1 | ⟨1, _⟩ => C₁ m₁.2.1 | ⟨2, _⟩ => C₁ m₁.2.2) (shiftZ1 u))
                ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ d₁ hd₁ ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩ := by
              unfold shiftedSym; split_ifs <;> rfl
            rw [hsw, h1]
          · have h2 := hm2.2 t; dsimp only at h2
            have hsw : shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 u))
                m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩ =
              shiftedSym hd (fun idx : Fin 3 => shiftedLongEnc hm hM₂ enc₂ x₂₀ (match idx with
                  | ⟨0, _⟩ => C₂ m₂.1 | ⟨1, _⟩ => C₂ m₂.2.1 | ⟨2, _⟩ => C₂ m₂.2.2) (shiftZ2 u))
                ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ d₂ hd₂ ⟨(a - L) * m + t.val, by have := t.isLt; omega⟩ := by
              unfold shiftedSym; split_ifs <;> rfl
            rw [hsw, h2]
        rw [hrew z, hrew z']
        have htl1 : trueLab1 z m₁ d₁ a = trueLab1 z' m₁ d₁ a := by
          dsimp only [trueLab1, centerIdx]
          have hlt : eligBase m n L d₁ a + L + 1 < B := by
            have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
              (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z) hd₁ he1).1; omega
          rw [dif_pos hlt]; congr 1
          exact hz1_eq ⟨L + 1, by omega⟩
        have htl2 : trueLab2 z m₂ d₂ a = trueLab2 z' m₂ d₂ a := by
          dsimp only [trueLab2, centerIdx]
          have hlt : eligBase m n L d₂ a + L + 1 < B := by
            have := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
              (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 z) hd₂ he2).1; omega
          rw [dif_pos hlt]; congr 1
          exact hz2_eq ⟨L + 1, by omega⟩
        rw [htl1, htl2]
        refine Finset.sum_congr rfl fun y' _ => ?_
        congr 2; funext t; apply Prod.ext
        · have h1 : (fun blk : Fin (2 * L + 2) => shiftAdd hM₁ (pickC1 m₁ (eligBlock m n L d₁ a) ⟨eligBase m n L d₁ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z) hd₁ he1).1
              have := blk.isLt; omega⟩)
            (shiftZ1 z ⟨eligBase m n L d₁ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z) hd₁ he1).1
              have := blk.isLt; omega⟩)) =
            (fun blk : Fin (2 * L + 2) => shiftAdd hM₁ (pickC1 m₁ (eligBlock m n L d₁ a) ⟨eligBase m n L d₁ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z') hd₁ he1).1
              have := blk.isLt; omega⟩)
            (shiftZ1 z' ⟨eligBase m n L d₁ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z') hd₁ he1).1
              have := blk.isLt; omega⟩)) := funext fun blk => by rw [hz1_eq blk]
          rw [h1]
        · have h2 : (fun blk : Fin (2 * L + 2) => shiftAdd hM₂ (pickC2 m₂ (eligBlock m n L d₂ a) ⟨eligBase m n L d₂ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 z) hd₂ he2).1
              have := blk.isLt; omega⟩)
            (shiftZ2 z ⟨eligBase m n L d₂ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 z) hd₂ he2).1
              have := blk.isLt; omega⟩)) =
            (fun blk : Fin (2 * L + 2) => shiftAdd hM₂ (pickC2 m₂ (eligBlock m n L d₂ a) ⟨eligBase m n L d₂ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 z') hd₂ he2).1
              have := blk.isLt; omega⟩)
            (shiftZ2 z' ⟨eligBase m n L d₂ a + blk.val, by
              have := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 z') hd₂ he2).1
              have := blk.isLt; omega⟩)) := funext fun blk => by rw [hz2_eq blk]
          rw [h2]
      -- Now bound `|errSum z - errSum z'|` by averaging `≤ Aff.card ≤ 6 * L + 6`!
      have hcard_m : ((Fintype.card msgTriple1 * Fintype.card msgTriple2 : ℕ) : ℝ) =
          (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) := by
        simp only [msgTriple1, msgTriple2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have hden_pos : (0 : ℝ) < (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) := by positivity
      calc |errSum z d₁ d₂ hd₁ hd₂ - errSum z' d₁ d₂ hd₁ hd₂|
          = ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
              |∑ m₁ : msgTriple1, ∑ m₂ : msgTriple2, ∑ a ∈ Elig d₁ d₂,
                (termVal z m₁ m₂ a - termVal z' m₁ m₂ a)| := by
            dsimp only [errSum]
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
            congr 2
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            rw [← Finset.sum_sub_distrib]
        _ ≤ ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
              ∑ m₁ : msgTriple1, ∑ m₂ : msgTriple2, ∑ a ∈ Elig d₁ d₂,
                |termVal z m₁ m₂ a - termVal z' m₁ m₂ a| := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m₁ _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m₂ _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
              ∑ _m₁ : msgTriple1, ∑ _m₂ : msgTriple2, (Aff.card : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => ?_
            calc ∑ a ∈ Elig d₁ d₂, |termVal z m₁ m₂ a - termVal z' m₁ m₂ a|
                ≤ ∑ a ∈ Elig d₁ d₂, (if a ∈ Aff then (1 : ℝ) else 0) := by
                  refine Finset.sum_le_sum fun a ha => ?_
                  by_cases hA : a ∈ Aff
                  · rw [if_pos hA]
                    have h1 := hterm_mem z m₁ m₂ a; have h2 := hterm_mem z' m₁ m₂ a
                    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
                  · rw [if_neg hA, hterm_eq m₁ m₂ a ha hA, sub_self, abs_zero]
              _ = (((Elig d₁ d₂).filter (fun a => a ∈ Aff)).card : ℝ) := by rw [Finset.sum_boole]
              _ ≤ (Aff.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (fun a ha => (Finset.mem_filter.mp ha).2)
        _ = (Aff.card : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (Fintype.card msgTriple1 : ℝ) * ((Fintype.card msgTriple2 : ℝ) * (Aff.card : ℝ)) =
                (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) * (Aff.card : ℝ) := by
              rw [← hcard_m]; push_cast; ring
            rw [this, ← mul_assoc, one_div_mul_cancel hden_pos.ne', one_mul]
        _ ≤ (6 * L + 6 : ℝ) := by exact_mod_cast hAff_card
    -- (c) Apply `hmc.upper_tail`!
    have hS_pos : (0 : ℝ) < ∑ _i : Fin (B + B), (6 * L + 6 : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; positivity
    have hS_eq : (∑ _i : Fin (B + B), (6 * L + 6 : ℝ) ^ 2) = 2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
    have hmc_res := hmc.upper_tail
      (fun i : Fin (B + B) =>
        haveI : Nonempty (ShiftAlpha B M₁ M₂ i) := by
          unfold ShiftAlpha; split_ifs
          · exact ⟨⟨0, hM₁⟩⟩
          · exact ⟨⟨0, hM₂⟩⟩
        (ProbDist.uniform : ProbDist (ShiftAlpha B M₁ M₂ i)))
      (fun z => errSum z d₁ d₂ hd₁ hd₂)
      (fun _ => (6 * L + 6 : ℝ)) (fun _ => by positivity) hdiff_err
      (η * (B : ℝ)) (by positivity) hS_pos
    rw [hS_eq] at hmc_res
    refine le_trans ?_ hmc_res
    unfold distProb; refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; dsimp only [P, shiftProdDist] at hE_err; dsimp only at h1; linarith [hE_err]
    · exact P.nonneg z
    · exact le_rfl
  -- Bound 2: For every `(d₁, d₂)`, `Pr_z[falseProb1 z d₁ d₂ ≥ ε / 4] ≤ (4 / ε) * (d/m + 1) * exp(-2*(h/8)² / (9*B))`
  -- (and symmetrically for `falseProb2`) via Markov + `marker_mismatch_mcDiarmid`!
  have hfalse1_tail : ∀ (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d),
      @distProb _ _ P (fun z => ε / 4 ≤ falseProb1 z d₁ d₂) (Classical.decPred _) ≤
        (4 / ε) * ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
    intro d₁ d₂ hd₁ hd₂
    by_cases hM1_one : M₁' = 1
    · have h0 : ∀ z, ¬ (ε / 4 ≤ falseProb1 z d₁ d₂) := fun z => by
        dsimp only [falseProb1]; rw [if_pos hM1_one]; linarith
      unfold distProb; simp_rw [if_neg (h0 _)]; simp; positivity
    · -- Markov: `(ε / 4) * Pr[falseProb1 ≥ ε / 4] ≤ E_z[falseProb1]`
      have hmark : (ε / 4) * @distProb _ _ P (fun z => ε / 4 ≤ falseProb1 z d₁ d₂) (Classical.decPred _) ≤
          distExpect P (fun z => falseProb1 z d₁ d₂) := by
        unfold distProb distExpect
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        have hfp_nn : 0 ≤ falseProb1 z d₁ d₂ := by
          dsimp only [falseProb1]; rw [if_neg hM1_one]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        split_ifs with h1
        · calc (ε / 4) * P.pmf z = P.pmf z * (ε / 4) := mul_comm _ _
            _ ≤ P.pmf z * falseProb1 z d₁ d₂ := mul_le_mul_of_nonneg_left h1 (P.nonneg z)
        · rw [mul_zero]; exact mul_nonneg (P.nonneg z) hfp_nn
      -- Bound `E_z[falseProb1]` by applying `marker_mismatch_mcDiarmid` to each `(m₁, a)` with `a ≠ d₁ / m`!
      have hE_fp1 : distExpect P (fun z => falseProb1 z d₁ d₂) ≤
          ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
        have hM1_2 : 2 ≤ M₁ := hM₁_ge2 hM1_one
        haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
        have hsingle_a : ∀ (m₁ : msgTriple1) (a : Fin (d / m + 1)), a.val ≠ d₁ / m →
            distExpect P (fun z =>
              if 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                a.val + k.val ∈ Elig d₁ d₂ ∧
                trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
              then (1 : ℝ) else 0) ≤
            Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
          intro m₁ a hane
          let K_elig : Finset (Fin h) := Finset.univ.filter (fun k => a.val + k.val ∈ Elig d₁ d₂)
          have hK_card : h - (12 * L + 36) ≤ K_elig.card := by
            have hcompl : (Finset.univ \ K_elig).card ≤ 12 * L + 36 := by
              have hsub : (Finset.univ \ K_elig) ⊆
                  Finset.univ.filter (fun k : Fin h => ¬ isUserElig B m n d L d₁ (a.val + k.val)) ∪
                  Finset.univ.filter (fun k : Fin h => ¬ isUserElig B m n d L d₂ (a.val + k.val)) := by
                intro k hk
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
                  Finset.mem_union, K_elig, Elig, Finset.mem_range] at hk ⊢
                by_contra hnot; push_neg at hnot
                apply hk
                refine ⟨?_, hnot.1, hnot.2⟩
                have hwin := hnot.1.2.1
                have : a.val + k.val ≤ (n + d) / m := by
                  have : (a.val + k.val) * m ≤ n + d := le_trans (Nat.mul_le_mul_right m (by omega)) hwin
                  exact (Nat.le_div_iff_mul_le hm).mpr this
                omega
              have h1 := card_not_userElig_shift_le (q₀ := a.val) hm hBm hnBm hd₁ hd (Nat.lt_succ_iff.mp a.isLt) hL hB
              have h2 := card_not_userElig_shift_le (q₀ := a.val) hm hBm hnBm hd₂ hd (Nat.lt_succ_iff.mp a.isLt) hL hB
              have hle1 : (Finset.univ.filter (fun k : Fin h => ¬ isUserElig B m n d L d₁ (a.val + k.val))).card ≤ 6 * L + 18 :=
                le_trans (Finset.card_le_card_of_injOn (f := fun k : Fin h => (⟨k.val, by have := k.isLt; omega⟩ : Fin B))
                  (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
                  (fun x _ y _ hxy => Fin.ext (by dsimp only at hxy; exact congrArg (Fin.val (n := B)) hxy))) h1
              have hle2 : (Finset.univ.filter (fun k : Fin h => ¬ isUserElig B m n d L d₂ (a.val + k.val))).card ≤ 6 * L + 18 :=
                le_trans (Finset.card_le_card_of_injOn (f := fun k : Fin h => (⟨k.val, by have := k.isLt; omega⟩ : Fin B))
                  (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
                  (fun x _ y _ hxy => Fin.ext (by dsimp only at hxy; exact congrArg (Fin.val (n := B)) hxy))) h2
              calc (Finset.univ \ K_elig).card
                  ≤ _ := Finset.card_le_card hsub
                _ ≤ _ := Finset.card_union_le _ _
                _ ≤ 12 * L + 36 := by omega
            have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K_elig)
            rw [Finset.card_univ, Fintype.card_fin] at htot; omega
          -- Check `j(k) = centerIdx d₁ (a + k)` satisfies `j(k) ≠ k` on `K_elig` and `≤ 2` preimages!
          let j : Fin h → Fin B := fun k => centerIdx d₁ (a.val + k.val)
          let c : Fin h → Fin M₁ := fun k => pickC1 m₁ (eligBlock m n L d₁ (a.val + k.val)) (j k)
          have hjne : ∀ k ∈ K_elig, (j k).val ≠ k.val := by
            intro k hk
            have he1 : isUserElig B m n d L d₁ (a.val + k.val) :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2.1
            have hbase := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
              (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (fun _ => ⟨0, hM₁⟩) hd₁ he1).1
            have hjval : (j k).val = eligBase m n L d₁ (a.val + k.val) + L + 1 := by
              dsimp only [j, centerIdx]; rw [dif_pos (by omega)]
            rw [hjval]
            rcases he1.2.2 with hprev | hcurr | hnext
            · -- Block -1: `eligBase + L + 1 ≥ (n - d₁) / m ≥ (n - d) / m ≥ h > k.val`
              have hdiv_ge : (n - d₁) / m ≤ eligBase m n L d₁ (a.val + k.val) + L + 1 := by
                unfold eligBase; rw [if_pos hprev.1]; dsimp only
                have hge : (n - d₁) / m ≤ (n - d₁ + (a.val + k.val - L) * m) / m :=
                  Nat.div_le_div_right (Nat.le_add_right _ _)
                split_ifs <;> omega
              have hnd_ge : (n - d) / m ≤ (n - d₁) / m := Nat.div_le_div_right (by omega)
              have := k.isLt; omega
            · -- Block 0: `eligBase + L + 1 = a.val + k.val - d₁ / m ≠ k.val` (since `a.val ≠ d₁ / m`)
              have hcurr_eq := (eligBase_add_eq hm he1.1).1 ⟨hcurr.1, le_trans hcurr.2 (Nat.add_le_add_left hBm d₁)⟩
              have hq_le : d₁ / m ≤ a.val + k.val := by
                have : (d₁ / m) * m ≤ (a.val + k.val - L) * m := le_trans (Nat.div_mul_le_self d₁ m) (by omega)
                have := Nat.le_of_mul_le_mul_right this hm; omega
              omega
            · -- Block +1: impossible because `(a + k) * m ≤ d + h * m < n ≤ d₁ + n`!
              exfalso
              have ha_le : a.val * m ≤ d := le_trans (Nat.mul_le_mul_right m (by have := a.isLt; omega)) (Nat.div_mul_le_self d m)
              have hk_le : (k.val + 1) * m ≤ n - d := le_trans (Nat.mul_le_mul_right m (by have := k.isLt; omega))
                (le_trans (Nat.mul_le_mul_right m hh_nd) (Nat.div_mul_le_self (n - d) m))
              rw [add_mul, one_mul] at hk_le
              have hsum : (a.val + k.val) * m < n := by rw [add_mul]; omega
              have : (a.val + k.val - L) * m ≤ (a.val + k.val) * m := Nat.mul_le_mul_right m (by omega)
              omega
          have hpre : ∀ r : Fin B, (K_elig.filter (fun k => j k = r)).card ≤ 2 := by
            intro r
            -- Partition by `eligBlock ∈ {0, 1}` (block 2 is empty on `K_elig` as just shown!)
            have hno2 : ∀ k ∈ K_elig, eligBlock m n L d₁ (a.val + k.val) ≠ ⟨2, by omega⟩ := by
              intro k hk
              have he1 : isUserElig B m n d L d₁ (a.val + k.val) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2.1
              have hmul : (a.val + k.val - L) * m + (2 * L + 1) * m = (a.val + k.val + L + 1) * m := by
                rw [← add_mul]; congr 1; have := he1.1; omega
              have hpos : m ≤ (2 * L + 1) * m := Nat.le_mul_of_pos_left m (by omega)
              rcases he1.2.2 with hprev | hcurr | hnext
              · unfold eligBlock; rw [if_pos hprev.1]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
              · unfold eligBlock; rw [if_neg (by omega), if_pos ⟨hcurr.1, le_trans hcurr.2 (Nat.add_le_add_left hBm d₁)⟩]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
              · exfalso
                have ha_le : a.val * m ≤ d := le_trans (Nat.mul_le_mul_right m (by have := a.isLt; omega)) (Nat.div_mul_le_self d m)
                have hk_le : (k.val + 1) * m ≤ n - d := le_trans (Nat.mul_le_mul_right m (by have := k.isLt; omega))
                  (le_trans (Nat.mul_le_mul_right m hh_nd) (Nat.div_mul_le_self (n - d) m))
                rw [add_mul, one_mul] at hk_le
                have hsum : (a.val + k.val) * m < n := by rw [add_mul]; omega
                have : (a.val + k.val - L) * m ≤ (a.val + k.val) * m := Nat.mul_le_mul_right m (by omega)
                omega
            have hinj : Set.InjOn (fun k : Fin h => eligBlock m n L d₁ (a.val + k.val))
                ((K_elig.filter (fun k => j k = r)) : Set (Fin h)) := by
              intro k₁ hk₁ k₂ hk₂ hblk
              simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
              have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁.1).2).2.1
              have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂.1).2).2.1
              have hb1 := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (fun _ => ⟨0, hM₁⟩) hd₁ he1).1
              have hb2 := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (fun _ => ⟨0, hM₁⟩) hd₁ he2).1
              have hj1 : (j k₁).val = eligBase m n L d₁ (a.val + k₁.val) + L + 1 := by
                dsimp only [j, centerIdx]; rw [dif_pos (by omega)]
              have hj2 : (j k₂).val = eligBase m n L d₁ (a.val + k₂.val) + L + 1 := by
                dsimp only [j, centerIdx]; rw [dif_pos (by omega)]
              have hbase_eq : eligBase m n L d₁ (a.val + k₁.val) = eligBase m n L d₁ (a.val + k₂.val) := by
                have := congrArg Fin.val (hk₁.2.trans hk₂.2.symm); omega
              have hsum_eq := eligBase_inj_same_block hm hBm he1 he2 hblk hbase_eq
              exact Fin.ext (by omega)
            have hmaps : Set.MapsTo (fun k : Fin h => eligBlock m n L d₁ (a.val + k.val))
                ((K_elig.filter (fun k => j k = r)) : Set (Fin h))
                (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 3)) : Set (Fin 3)) := by
              intro k hk
              have hkE := (Finset.mem_filter.mp hk).1
              have hn2 := hno2 k hkE
              have hlt := (eligBlock m n L d₁ (a.val + k.val)).isLt
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
              rcases hval : (eligBlock m n L d₁ (a.val + k.val)).val with _ | _ | n_blk
              · left; exact Fin.ext hval
              · right; exact Fin.ext hval
              · exfalso; have : n_blk = 0 := by omega
                subst this; exact hn2 (Fin.ext hval)
            calc (K_elig.filter (fun k => j k = r)).card
                ≤ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 3)).card :=
                  Finset.card_le_card_of_injOn _ hmaps hinj
              _ ≤ 2 := Finset.card_le_two
          -- Marginalize `P` onto `z₁` (since the indicator depends only on `shiftZ1 z`) and apply `marker_mismatch_mcDiarmid`!
          have hmarg_z1 : distExpect P (fun z =>
              if 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                a.val + k.val ∈ Elig d₁ d₂ ∧
                trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
              then (1 : ℝ) else 0) =
            @distProb _ _ (piProdDist (fun _ : Fin B => (ProbDist.uniform : ProbDist (Fin M₁))))
              (fun z₁ => ((K_elig.filter (fun k =>
                shiftAdd hM₁ (c k) (z₁ (j k)) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card : ℝ) ≤ (h : ℝ) / 3)
              (Classical.decPred _) := by
            unfold distExpect distProb; dsimp only [P]
            simp_rw [shiftProdDist_pmf hM₁ hM₂]
            rw [← Finset.mul_sum]
            rw [Fintype.sum_equiv (shiftEquiv B M₁ M₂)
              (fun z => if 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                a.val + k.val ∈ Elig d₁ d₂ ∧
                trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
                then (1 : ℝ) else 0)
              (fun p => if 3 * ((K_elig.filter (fun k =>
                shiftAdd hM₁ (c k) (p.1 (j k)) ≠ p.1 ⟨k.val, by have := k.isLt; omega⟩)).card) ≤ h
                then (1 : ℝ) else 0) (fun z => by
                have hset : (Finset.univ : Finset (Fin h)).filter (fun k =>
                    a.val + k.val ∈ Elig d₁ d₂ ∧
                    trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩) =
                  K_elig.filter (fun k =>
                    shiftAdd hM₁ (c k) (shiftZ1 z (j k)) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩) := by
                  ext k; simp [K_elig, trueLab1, c, j]
                simp only [shiftEquiv, Equiv.coe_fn_mk, hset]; exact if_congr Iff.rfl rfl rfl)]
            rw [Fintype.sum_prod_type]
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum]; push_cast
            have hP1 : ∀ z₁ : Fin B → Fin M₁,
                (piProdDist (fun _ : Fin B => (ProbDist.uniform : ProbDist (Fin M₁)))).pmf z₁ = 1 / (M₁ : ℝ) ^ B := fun z₁ => by
              simp [piProdDist, ProbDist.uniform, Finset.prod_const]
            simp_rw [hP1]
            have hM₂_ne : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
            have hmul : 1 / ((M₁ : ℝ) ^ B * (M₂ : ℝ) ^ B) * (M₂ : ℝ) ^ B = 1 / (M₁ : ℝ) ^ B := by
              field_simp
            rw [← mul_assoc, hmul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z₁ _ => ?_
            have hiff : 3 * (K_elig.filter (fun k =>
                shiftAdd hM₁ (c k) (z₁ (j k)) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h ↔
              ((K_elig.filter (fun k =>
                shiftAdd hM₁ (c k) (z₁ (j k)) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card : ℝ) ≤ (h : ℝ) / 3 := by
              set cnt := (K_elig.filter (fun k =>
                shiftAdd hM₁ (c k) (z₁ (j k)) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card
              constructor <;> intro hh
              · have : (3 : ℝ) * (cnt : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
                linarith
              · have : (3 : ℝ) * (cnt : ℝ) ≤ (h : ℝ) := by linarith
                exact_mod_cast this
            by_cases hc : 3 * (K_elig.filter (fun k =>
                shiftAdd hM₁ (c k) (z₁ (j k)) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
            · rw [if_pos hc, if_pos (hiff.mp hc), mul_one]
            · rw [if_neg hc, if_neg (mt hiff.mpr hc), mul_zero]
          rw [hmarg_z1]
          have hK_ge : (11 / 12 : ℝ) * (h : ℝ) ≤ (K_elig.card : ℝ) := by
            have h1 : (h : ℝ) - (12 * L + 36 : ℝ) ≤ (K_elig.card : ℝ) := by
              have hle : 12 * L + 36 ≤ h := by omega
              have hcast : ((h - (12 * L + 36) : ℕ) : ℝ) ≤ (K_elig.card : ℝ) := by exact_mod_cast hK_card
              rw [Nat.cast_sub hle] at hcast; push_cast at hcast; linarith
            have h2 : (12 * L + 36 : ℝ) ≤ (h : ℝ) / 12 := by
              have : (12 : ℝ) * (12 * L + 36 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h12L
              linarith
            linarith
          have ht_le : (h : ℝ) / 3 ≤ (K_elig.card : ℝ) / 2 := by linarith
          have hmc_m := marker_mismatch_mcDiarmid hmc hBpos hhB hM1_2 K_elig j hjne hpre c ((h : ℝ) / 3) ht_le
          refine le_trans hmc_m (Real.exp_le_exp.mpr ?_)
          have hdiff_ge : (h : ℝ) / 8 ≤ (K_elig.card : ℝ) / 2 - (h : ℝ) / 3 := by linarith
          have hsq : ((h : ℝ) / 8) ^ 2 ≤ ((K_elig.card : ℝ) / 2 - (h : ℝ) / 3) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) h]
          have hden_pos : (0 : ℝ) < 9 * (B : ℝ) := by positivity
          exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
        -- Sum over `m₁, m₂, a`
        unfold distExpect
        have hswap : ∑ z, P.pmf z * falseProb1 z d₁ d₂ =
            ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
              ∑ m₁ : msgTriple1, ∑ _m₂ : msgTriple2, ∑ a : Fin (d / m + 1),
                if a.val ≠ d₁ / m then
                  distExpect P (fun z =>
                    if 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                      a.val + k.val ∈ Elig d₁ d₂ ∧
                      trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
                    then (1 : ℝ) else 0)
                else 0 := by
          dsimp only [falseProb1, distExpect]; simp_rw [if_neg hM1_one]
          simp_rw [← mul_assoc, mul_comm (P.pmf _) (1 / _), mul_assoc, ← Finset.mul_sum]
          congr 1; simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hane : a.val ≠ d₁ / m
          · simp [hane]
          · simp [hane]
        rw [hswap]
        have hcard_m : ((Fintype.card msgTriple1 * Fintype.card msgTriple2 : ℕ) : ℝ) =
            (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) := by
          simp only [msgTriple1, msgTriple2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
        have hden_pos : (0 : ℝ) < (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) := by positivity
        calc _ ≤ ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
                ∑ _m₁ : msgTriple1, ∑ _m₂ : msgTriple2, ∑ _a : Fin (d / m + 1),
                  Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun a _ => ?_
              split_ifs with hane
              · exact hsingle_a m₁ a hane
              · positivity
          _ ≤ ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hcard_eq : (Fintype.card msgTriple1 : ℝ) * ((Fintype.card msgTriple2 : ℝ) *
                  (((d / m + 1 : ℕ) : ℝ) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))))) =
                  (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) * (((d / m + 1 : ℕ) : ℝ) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) := by
                rw [← hcard_m]; push_cast; ring
              rw [hcard_eq, ← mul_assoc, one_div_mul_cancel hden_pos.ne', one_mul]
              apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
              have hdiv_le : ((d / m : ℕ) : ℝ) ≤ (d : ℝ) / (m : ℝ) := Nat.cast_div_le
              push_cast; linarith
      have hdiv : @distProb _ _ P (fun z => ε / 4 ≤ falseProb1 z d₁ d₂) (Classical.decPred _) ≤
          (4 / ε) * distExpect P (fun z => falseProb1 z d₁ d₂) := by
        have h1 : (4 / ε) * ((ε / 4) * @distProb _ _ P (fun z => ε / 4 ≤ falseProb1 z d₁ d₂) (Classical.decPred _)) ≤
            (4 / ε) * distExpect P (fun z => falseProb1 z d₁ d₂) :=
          mul_le_mul_of_nonneg_left hmark (by positivity)
        have hcancel : (4 / ε) * (ε / 4) = 1 := by field_simp
        linarith [show (4 / ε) * ((ε / 4) * @distProb _ _ P (fun z => ε / 4 ≤ falseProb1 z d₁ d₂) (Classical.decPred _)) =
          @distProb _ _ P (fun z => ε / 4 ≤ falseProb1 z d₁ d₂) (Classical.decPred _) by rw [← mul_assoc, hcancel, one_mul]]
      calc _ ≤ (4 / ε) * distExpect P (fun z => falseProb1 z d₁ d₂) := hdiv
        _ ≤ (4 / ε) * (((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) :=
            mul_le_mul_of_nonneg_left hE_fp1 (by positivity)
        _ = _ := by ring
  -- Bound 3: Symmetric false-marker bound for user 2!
  have hfalse2_tail : ∀ (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d),
      @distProb _ _ P (fun z => ε / 4 ≤ falseProb2 z d₁ d₂) (Classical.decPred _) ≤
        (4 / ε) * ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
    intro d₁ d₂ hd₁ hd₂
    by_cases hM2_one : M₂' = 1
    · have h0 : ∀ z, ¬ (ε / 4 ≤ falseProb2 z d₁ d₂) := fun z => by
        dsimp only [falseProb2]; rw [if_pos hM2_one]; linarith
      unfold distProb; simp_rw [if_neg (h0 _)]; simp; positivity
    · have hmark : (ε / 4) * @distProb _ _ P (fun z => ε / 4 ≤ falseProb2 z d₁ d₂) (Classical.decPred _) ≤
          distExpect P (fun z => falseProb2 z d₁ d₂) := by
        unfold distProb distExpect; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        have hfp_nn : 0 ≤ falseProb2 z d₁ d₂ := by
          dsimp only [falseProb2]; rw [if_neg hM2_one]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        split_ifs with h1
        · calc (ε / 4) * P.pmf z = P.pmf z * (ε / 4) := mul_comm _ _
            _ ≤ P.pmf z * falseProb2 z d₁ d₂ := mul_le_mul_of_nonneg_left h1 (P.nonneg z)
        · rw [mul_zero]; exact mul_nonneg (P.nonneg z) hfp_nn
      have hE_fp2 : distExpect P (fun z => falseProb2 z d₁ d₂) ≤
          ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
        have hM2_2 : 2 ≤ M₂ := hM₂_ge2 hM2_one
        haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
        have hsingle_a : ∀ (m₂ : msgTriple2) (a : Fin (d / m + 1)), a.val ≠ d₂ / m →
            distExpect P (fun z =>
              if 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                a.val + k.val ∈ Elig d₁ d₂ ∧
                trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
              then (1 : ℝ) else 0) ≤
            Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
          intro m₂ a hane
          let K_elig : Finset (Fin h) := Finset.univ.filter (fun k => a.val + k.val ∈ Elig d₁ d₂)
          have hK_card : h - (12 * L + 36) ≤ K_elig.card := by
            have hcompl : (Finset.univ \ K_elig).card ≤ 12 * L + 36 := by
              have hsub : (Finset.univ \ K_elig) ⊆
                  Finset.univ.filter (fun k : Fin h => ¬ isUserElig B m n d L d₁ (a.val + k.val)) ∪
                  Finset.univ.filter (fun k : Fin h => ¬ isUserElig B m n d L d₂ (a.val + k.val)) := by
                intro k hk
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
                  Finset.mem_union, K_elig, Elig, Finset.mem_range] at hk ⊢
                by_contra hnot; push_neg at hnot; apply hk
                refine ⟨?_, hnot.1, hnot.2⟩
                have hwin := hnot.1.2.1
                have : a.val + k.val ≤ (n + d) / m :=
                  (Nat.le_div_iff_mul_le hm).mpr (le_trans (Nat.mul_le_mul_right m (by omega)) hwin)
                omega
              have h1 := card_not_userElig_shift_le (q₀ := a.val) hm hBm hnBm hd₁ hd (Nat.lt_succ_iff.mp a.isLt) hL hB
              have h2 := card_not_userElig_shift_le (q₀ := a.val) hm hBm hnBm hd₂ hd (Nat.lt_succ_iff.mp a.isLt) hL hB
              have hle1 : (Finset.univ.filter (fun k : Fin h => ¬ isUserElig B m n d L d₁ (a.val + k.val))).card ≤ 6 * L + 18 :=
                le_trans (Finset.card_le_card_of_injOn (f := fun k : Fin h => (⟨k.val, by have := k.isLt; omega⟩ : Fin B))
                  (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
                  (fun x _ y _ hxy => Fin.ext (by dsimp only at hxy; exact congrArg (Fin.val (n := B)) hxy))) h1
              have hle2 : (Finset.univ.filter (fun k : Fin h => ¬ isUserElig B m n d L d₂ (a.val + k.val))).card ≤ 6 * L + 18 :=
                le_trans (Finset.card_le_card_of_injOn (f := fun k : Fin h => (⟨k.val, by have := k.isLt; omega⟩ : Fin B))
                  (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
                  (fun x _ y _ hxy => Fin.ext (by dsimp only at hxy; exact congrArg (Fin.val (n := B)) hxy))) h2
              calc (Finset.univ \ K_elig).card ≤ _ := Finset.card_le_card hsub
                _ ≤ _ := Finset.card_union_le _ _
                _ ≤ 12 * L + 36 := by omega
            have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K_elig)
            rw [Finset.card_univ, Fintype.card_fin] at htot; omega
          let j : Fin h → Fin B := fun k => centerIdx d₂ (a.val + k.val)
          let c : Fin h → Fin M₂ := fun k => pickC2 m₂ (eligBlock m n L d₂ (a.val + k.val)) (j k)
          have hjne : ∀ k ∈ K_elig, (j k).val ≠ k.val := by
            intro k hk
            have he2 : isUserElig B m n d L d₂ (a.val + k.val) :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2.2
            have hbase := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
              (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (fun _ => ⟨0, hM₂⟩) hd₂ he2).1
            have hjval : (j k).val = eligBase m n L d₂ (a.val + k.val) + L + 1 := by
              dsimp only [j, centerIdx]; rw [dif_pos (by omega)]
            rw [hjval]
            rcases he2.2.2 with hprev | hcurr | hnext
            · have hdiv_ge : (n - d₂) / m ≤ eligBase m n L d₂ (a.val + k.val) + L + 1 := by
                unfold eligBase; rw [if_pos hprev.1]; dsimp only
                have hge : (n - d₂) / m ≤ (n - d₂ + (a.val + k.val - L) * m) / m :=
                  Nat.div_le_div_right (Nat.le_add_right _ _)
                split_ifs <;> omega
              have hnd_ge : (n - d) / m ≤ (n - d₂) / m := Nat.div_le_div_right (by omega)
              have := k.isLt; omega
            · have hcurr_eq := (eligBase_add_eq hm he2.1).1 ⟨hcurr.1, le_trans hcurr.2 (Nat.add_le_add_left hBm d₂)⟩
              have hq_le : d₂ / m ≤ a.val + k.val := by
                have : (d₂ / m) * m ≤ (a.val + k.val - L) * m := le_trans (Nat.div_mul_le_self d₂ m) (by omega)
                have := Nat.le_of_mul_le_mul_right this hm; omega
              omega
            · exfalso
              have ha_le : a.val * m ≤ d := le_trans (Nat.mul_le_mul_right m (by have := a.isLt; omega)) (Nat.div_mul_le_self d m)
              have hk_le : (k.val + 1) * m ≤ n - d := le_trans (Nat.mul_le_mul_right m (by have := k.isLt; omega))
                (le_trans (Nat.mul_le_mul_right m hh_nd) (Nat.div_mul_le_self (n - d) m))
              rw [add_mul, one_mul] at hk_le
              have hsum : (a.val + k.val) * m < n := by rw [add_mul]; omega
              have : (a.val + k.val - L) * m ≤ (a.val + k.val) * m := Nat.mul_le_mul_right m (by omega)
              omega
          have hpre : ∀ r : Fin B, (K_elig.filter (fun k => j k = r)).card ≤ 2 := by
            intro r
            have hno2 : ∀ k ∈ K_elig, eligBlock m n L d₂ (a.val + k.val) ≠ ⟨2, by omega⟩ := by
              intro k hk
              have he2 : isUserElig B m n d L d₂ (a.val + k.val) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2.2
              have hmul : (a.val + k.val - L) * m + (2 * L + 1) * m = (a.val + k.val + L + 1) * m := by
                rw [← add_mul]; congr 1; have := he2.1; omega
              have hpos : m ≤ (2 * L + 1) * m := Nat.le_mul_of_pos_left m (by omega)
              rcases he2.2.2 with hprev | hcurr | hnext
              · unfold eligBlock; rw [if_pos hprev.1]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
              · unfold eligBlock; rw [if_neg (by omega), if_pos ⟨hcurr.1, le_trans hcurr.2 (Nat.add_le_add_left hBm d₂)⟩]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
              · exfalso
                have ha_le : a.val * m ≤ d := le_trans (Nat.mul_le_mul_right m (by have := a.isLt; omega)) (Nat.div_mul_le_self d m)
                have hk_le : (k.val + 1) * m ≤ n - d := le_trans (Nat.mul_le_mul_right m (by have := k.isLt; omega))
                  (le_trans (Nat.mul_le_mul_right m hh_nd) (Nat.div_mul_le_self (n - d) m))
                rw [add_mul, one_mul] at hk_le
                have hsum : (a.val + k.val) * m < n := by rw [add_mul]; omega
                have : (a.val + k.val - L) * m ≤ (a.val + k.val) * m := Nat.mul_le_mul_right m (by omega)
                omega
            have hinj : Set.InjOn (fun k : Fin h => eligBlock m n L d₂ (a.val + k.val))
                ((K_elig.filter (fun k => j k = r)) : Set (Fin h)) := by
              intro k₁ hk₁ k₂ hk₂ hblk
              simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
              have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁.1).2).2.2
              have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂.1).2).2.2
              have hb1 := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (fun _ => ⟨0, hM₂⟩) hd₂ he1).1
              have hb2 := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (fun _ => ⟨0, hM₂⟩) hd₂ he2).1
              have hj1 : (j k₁).val = eligBase m n L d₂ (a.val + k₁.val) + L + 1 := by
                dsimp only [j, centerIdx]; rw [dif_pos (by omega)]
              have hj2 : (j k₂).val = eligBase m n L d₂ (a.val + k₂.val) + L + 1 := by
                dsimp only [j, centerIdx]; rw [dif_pos (by omega)]
              have hbase_eq : eligBase m n L d₂ (a.val + k₁.val) = eligBase m n L d₂ (a.val + k₂.val) := by
                have := congrArg Fin.val (hk₁.2.trans hk₂.2.symm); omega
              have hsum_eq := eligBase_inj_same_block hm hBm he1 he2 hblk hbase_eq
              exact Fin.ext (by omega)
            have hmaps : Set.MapsTo (fun k : Fin h => eligBlock m n L d₂ (a.val + k.val))
                ((K_elig.filter (fun k => j k = r)) : Set (Fin h))
                (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 3)) : Set (Fin 3)) := by
              intro k hk
              have hkE := (Finset.mem_filter.mp hk).1
              have hn2 := hno2 k hkE
              have hlt := (eligBlock m n L d₂ (a.val + k.val)).isLt
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
              rcases hval : (eligBlock m n L d₂ (a.val + k.val)).val with _ | _ | n_blk
              · left; exact Fin.ext hval
              · right; exact Fin.ext hval
              · exfalso; have : n_blk = 0 := by omega
                subst this; exact hn2 (Fin.ext hval)
            exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) Finset.card_le_two
          have hmarg_z2 : distExpect P (fun z =>
              if 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                a.val + k.val ∈ Elig d₁ d₂ ∧
                trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
              then (1 : ℝ) else 0) =
            @distProb _ _ (piProdDist (fun _ : Fin B => (ProbDist.uniform : ProbDist (Fin M₂))))
              (fun z₂ => ((K_elig.filter (fun k =>
                shiftAdd hM₂ (c k) (z₂ (j k)) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card : ℝ) ≤ (h : ℝ) / 3)
              (Classical.decPred _) := by
            unfold distExpect distProb; dsimp only [P]
            simp_rw [shiftProdDist_pmf hM₁ hM₂]
            rw [← Finset.mul_sum]
            rw [Fintype.sum_equiv (shiftEquiv B M₁ M₂)
              (fun z => if 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                a.val + k.val ∈ Elig d₁ d₂ ∧
                trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
                then (1 : ℝ) else 0)
              (fun p => if 3 * ((K_elig.filter (fun k =>
                shiftAdd hM₂ (c k) (p.2 (j k)) ≠ p.2 ⟨k.val, by have := k.isLt; omega⟩)).card) ≤ h
                then (1 : ℝ) else 0) (fun z => by
                have hset : (Finset.univ : Finset (Fin h)).filter (fun k =>
                    a.val + k.val ∈ Elig d₁ d₂ ∧
                    trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩) =
                  K_elig.filter (fun k =>
                    shiftAdd hM₂ (c k) (shiftZ2 z (j k)) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩) := by
                  ext k; simp [K_elig, trueLab2, c, j]
                simp only [shiftEquiv, Equiv.coe_fn_mk, hset]; exact if_congr Iff.rfl rfl rfl)]
            rw [Fintype.sum_prod_type_right]
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum]; push_cast
            have hP2 : ∀ z₂ : Fin B → Fin M₂,
                (piProdDist (fun _ : Fin B => (ProbDist.uniform : ProbDist (Fin M₂)))).pmf z₂ = 1 / (M₂ : ℝ) ^ B := fun z₂ => by
              simp [piProdDist, ProbDist.uniform, Finset.prod_const]
            simp_rw [hP2]
            have hM₁_ne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
            have hmul : 1 / ((M₁ : ℝ) ^ B * (M₂ : ℝ) ^ B) * (M₁ : ℝ) ^ B = 1 / (M₂ : ℝ) ^ B := by
              field_simp
            rw [← mul_assoc, hmul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z₂ _ => ?_
            have hiff : 3 * (K_elig.filter (fun k =>
                shiftAdd hM₂ (c k) (z₂ (j k)) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h ↔
              ((K_elig.filter (fun k =>
                shiftAdd hM₂ (c k) (z₂ (j k)) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card : ℝ) ≤ (h : ℝ) / 3 := by
              set cnt := (K_elig.filter (fun k =>
                shiftAdd hM₂ (c k) (z₂ (j k)) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card
              constructor <;> intro hh
              · have : (3 : ℝ) * (cnt : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
                linarith
              · have : (3 : ℝ) * (cnt : ℝ) ≤ (h : ℝ) := by linarith
                exact_mod_cast this
            by_cases hc : 3 * (K_elig.filter (fun k =>
                shiftAdd hM₂ (c k) (z₂ (j k)) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
            · rw [if_pos hc, if_pos (hiff.mp hc), mul_one]
            · rw [if_neg hc, if_neg (mt hiff.mpr hc), mul_zero]
          rw [hmarg_z2]
          have hK_ge : (11 / 12 : ℝ) * (h : ℝ) ≤ (K_elig.card : ℝ) := by
            have h1 : (h : ℝ) - (12 * L + 36 : ℝ) ≤ (K_elig.card : ℝ) := by
              have hle : 12 * L + 36 ≤ h := by omega
              have hcast : ((h - (12 * L + 36) : ℕ) : ℝ) ≤ (K_elig.card : ℝ) := by exact_mod_cast hK_card
              rw [Nat.cast_sub hle] at hcast; push_cast at hcast; linarith
            have h2 : (12 * L + 36 : ℝ) ≤ (h : ℝ) / 12 := by
              have : (12 : ℝ) * (12 * L + 36 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h12L
              linarith
            linarith
          have ht_le : (h : ℝ) / 3 ≤ (K_elig.card : ℝ) / 2 := by linarith
          have hmc_m := marker_mismatch_mcDiarmid hmc hBpos hhB hM2_2 K_elig j hjne hpre c ((h : ℝ) / 3) ht_le
          refine le_trans hmc_m (Real.exp_le_exp.mpr ?_)
          have hdiff_ge : (h : ℝ) / 8 ≤ (K_elig.card : ℝ) / 2 - (h : ℝ) / 3 := by linarith
          have hsq : ((h : ℝ) / 8) ^ 2 ≤ ((K_elig.card : ℝ) / 2 - (h : ℝ) / 3) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) h]
          have hden_pos : (0 : ℝ) < 9 * (B : ℝ) := by positivity
          exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
        unfold distExpect
        have hswap : ∑ z, P.pmf z * falseProb2 z d₁ d₂ =
            ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
              ∑ _m₁ : msgTriple1, ∑ m₂ : msgTriple2, ∑ a : Fin (d / m + 1),
                if a.val ≠ d₂ / m then
                  distExpect P (fun z =>
                    if 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                      a.val + k.val ∈ Elig d₁ d₂ ∧
                      trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
                    then (1 : ℝ) else 0)
                else 0 := by
          dsimp only [falseProb2, distExpect]; simp_rw [if_neg hM2_one]
          simp_rw [← mul_assoc, mul_comm (P.pmf _) (1 / _), mul_assoc, ← Finset.mul_sum]
          congr 1; simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hane : a.val ≠ d₂ / m <;> simp [hane]
        rw [hswap]
        have hcard_m : ((Fintype.card msgTriple1 * Fintype.card msgTriple2 : ℕ) : ℝ) =
            (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) := by
          simp only [msgTriple1, msgTriple2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
        have hden_pos : (0 : ℝ) < (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) := by positivity
        calc _ ≤ ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
                ∑ _m₁ : msgTriple1, ∑ _m₂ : msgTriple2, ∑ _a : Fin (d / m + 1),
                  Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun m₂ _ => Finset.sum_le_sum fun a _ => ?_
              split_ifs with hane
              · exact hsingle_a m₂ a hane
              · positivity
          _ ≤ ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hcard_eq : (Fintype.card msgTriple1 : ℝ) * ((Fintype.card msgTriple2 : ℝ) *
                  (((d / m + 1 : ℕ) : ℝ) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))))) =
                  (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ) * (((d / m + 1 : ℕ) : ℝ) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) := by
                rw [← hcard_m]; push_cast; ring
              rw [hcard_eq, ← mul_assoc, one_div_mul_cancel hden_pos.ne', one_mul]
              apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
              have hdiv_le : ((d / m : ℕ) : ℝ) ≤ (d : ℝ) / (m : ℝ) := Nat.cast_div_le
              push_cast; linarith
      have hdiv : @distProb _ _ P (fun z => ε / 4 ≤ falseProb2 z d₁ d₂) (Classical.decPred _) ≤
          (4 / ε) * distExpect P (fun z => falseProb2 z d₁ d₂) := by
        have h1 := mul_le_mul_of_nonneg_left hmark (show (0 : ℝ) ≤ 4 / ε by positivity)
        have hcancel : (4 / ε) * (ε / 4) = 1 := by field_simp
        linarith [show (4 / ε) * ((ε / 4) * @distProb _ _ P (fun z => ε / 4 ≤ falseProb2 z d₁ d₂) (Classical.decPred _)) =
          @distProb _ _ P (fun z => ε / 4 ≤ falseProb2 z d₁ d₂) (Classical.decPred _) by rw [← mul_assoc, hcancel, one_mul]]
      calc _ ≤ (4 / ε) * distExpect P (fun z => falseProb2 z d₁ d₂) := hdiv
        _ ≤ (4 / ε) * (((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) :=
            mul_le_mul_of_nonneg_left hE_fp2 (by positivity)
        _ = _ := by ring
  -- Union bound over all `(d₁, d₂) ∈ Fin (d + 1) × Fin (d + 1)` selects one good `z`!
  have hgood_z : ∃ z : ∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i,
      ∀ (d₁ d₂ : Fin (d + 1)),
        errSum z d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt) <
          (2 * (B : ℝ) + 4) * ξ + η * (B : ℝ) ∧
        falseProb1 z d₁.val d₂.val < ε / 4 ∧
        falseProb2 z d₁.val d₂.val < ε / 4 := by
    by_contra hall; push_neg at hall
    have h1_le : (1 : ℝ) ≤ ∑ d₁ : Fin (d + 1), ∑ d₂ : Fin (d + 1), (
        @distProb _ _ P (fun z => (2 * (B : ℝ) + 4) * ξ + η * (B : ℝ) ≤
          errSum z d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt)) (Classical.decPred _) +
        @distProb _ _ P (fun z => ε / 4 ≤ falseProb1 z d₁.val d₂.val) (Classical.decPred _) +
        @distProb _ _ P (fun z => ε / 4 ≤ falseProb2 z d₁.val d₂.val) (Classical.decPred _)) := by
      calc (1 : ℝ) = ∑ z, P.pmf z := P.sum_one.symm
        _ ≤ ∑ z, ∑ d₁ : Fin (d + 1), ∑ d₂ : Fin (d + 1), (
              (if (2 * (B : ℝ) + 4) * ξ + η * (B : ℝ) ≤
                errSum z d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt) then P.pmf z else 0) +
              (if ε / 4 ≤ falseProb1 z d₁.val d₂.val then P.pmf z else 0) +
              (if ε / 4 ≤ falseProb2 z d₁.val d₂.val then P.pmf z else 0)) := by
            refine Finset.sum_le_sum fun z _ => ?_
            obtain ⟨d₁, d₂, hbad⟩ := hall z
            have hterm_ge : P.pmf z ≤
                (if (2 * (B : ℝ) + 4) * ξ + η * (B : ℝ) ≤
                  errSum z d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt) then P.pmf z else 0) +
                (if ε / 4 ≤ falseProb1 z d₁.val d₂.val then P.pmf z else 0) +
                (if ε / 4 ≤ falseProb2 z d₁.val d₂.val then P.pmf z else 0) := by
              have hnn := P.nonneg z
              by_cases h1 : (2 * (B : ℝ) + 4) * ξ + η * (B : ℝ) ≤
                  errSum z d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt)
              · rw [if_pos h1]; split_ifs <;> linarith
              · push_neg at h1
                by_cases h2 : ε / 4 ≤ falseProb1 z d₁.val d₂.val
                · rw [if_neg (not_le.mpr h1), if_pos h2]; split_ifs <;> linarith
                · push_neg at h2
                  have h3 := hbad h1 h2
                  rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), if_pos h3]; linarith
            have hnn_all : ∀ a b : Fin (d + 1), (0 : ℝ) ≤
                (if (2 * (B : ℝ) + 4) * ξ + η * (B : ℝ) ≤
                  errSum z a.val b.val (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) then P.pmf z else 0) +
                (if ε / 4 ≤ falseProb1 z a.val b.val then P.pmf z else 0) +
                (if ε / 4 ≤ falseProb2 z a.val b.val then P.pmf z else 0) := fun _ _ => by
              have hnn := P.nonneg z; split_ifs <;> linarith
            have hs1 := Finset.single_le_sum (fun b _ => hnn_all d₁ b) (Finset.mem_univ d₂)
            have hs2 := Finset.single_le_sum
              (f := fun a : Fin (d + 1) => ∑ b : Fin (d + 1),
                ((if (2 * (B : ℝ) + 4) * ξ + η * (B : ℝ) ≤
                  errSum z a.val b.val (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) then P.pmf z else 0) +
                (if ε / 4 ≤ falseProb1 z a.val b.val then P.pmf z else 0) +
                (if ε / 4 ≤ falseProb2 z a.val b.val then P.pmf z else 0)))
              (fun a _ => Finset.sum_nonneg fun b _ => hnn_all a b) (Finset.mem_univ d₁)
            exact le_trans hterm_ge (le_trans hs1 hs2)
        _ = _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₂ _ => ?_
            simp only [Finset.sum_add_distrib, distProb]
    have hsum_ub : (∑ d₁ : Fin (d + 1), ∑ d₂ : Fin (d + 1), (
        @distProb _ _ P (fun z => (2 * (B : ℝ) + 4) * ξ + η * (B : ℝ) ≤
          errSum z d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt)) (Classical.decPred _) +
        @distProb _ _ P (fun z => ε / 4 ≤ falseProb1 z d₁.val d₂.val) (Classical.decPred _) +
        @distProb _ _ P (fun z => ε / 4 ≤ falseProb2 z d₁.val d₂.val) (Classical.decPred _))) < 1 := by
      calc _ ≤ ∑ _d₁ : Fin (d + 1), ∑ _d₂ : Fin (d + 1), (
              Real.exp (-2 * (η * (B : ℝ)) ^ 2 / (2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2))) +
              2 * (4 / ε) * ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) := by
            refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
            have h1 := herr_tail d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt)
            have h2 := hfalse1_tail d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt)
            have h3 := hfalse2_tail d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt)
            linarith
        _ = ((d + 1 : ℝ) ^ 2) * (
              Real.exp (-2 * (η * (B : ℝ)) ^ 2 / (2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2))) +
              2 * (4 / ε) * ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ < 1 := hunion
    linarith
  -- Extract the good shift vector `z` and verify `asyncMacBlockError ≤ ε` for every `(d₁, d₂)`!
  obtain ⟨z, hz⟩ := hgood_z
  refine ⟨shiftZ1 z, shiftZ2 z, fun d₁ d₂ hd₁ hd₂ => ?_⟩
  obtain ⟨herr_lt, hfp1_lt, hfp2_lt⟩ := hz ⟨d₁, Nat.lt_succ_of_le hd₁⟩ ⟨d₂, Nat.lt_succ_of_le hd₂⟩
  -- For any `(m₁, m₂, y)` where `longBlockDec ≠ (m₁.2.1, m₂.2.1)`, either `E_cnt ≥ E_thresh`,
  -- or some false candidate for user 1 has `3 * M_true1 ≤ h`, or some false candidate for user 2 has `3 * M_true2 ≤ h`!
  unfold asyncMacBlockError
  have hne0 : ¬ (M₁' = 0 ∨ M₂' = 0) := by omega
  rw [if_neg hne0]
  have hpointwise : ∀ (m₁ : msgTriple1) (m₂ : msgTriple2) (y : Fin (n + d) → Y),
      (if longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ (shiftZ1 z) (shiftZ2 z) y ≠ (m₁.2.1, m₂.2.1)
       then (1 : ℝ) else 0) ≤
      (((Elig d₁ d₂).filter (fun a => hatDec y a ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a))).card : ℝ) / E_thresh +
      (if M₁' = 1 then (0 : ℝ) else
        ∑ a : Fin (d / m + 1),
          if a.val ≠ d₁ / m ∧
             3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
               a.val + k.val ∈ Elig d₁ d₂ ∧
               trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
          then (1 : ℝ) else 0) +
      (if M₂' = 1 then (0 : ℝ) else
        ∑ a : Fin (d / m + 1),
          if a.val ≠ d₂ / m ∧
             3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
               a.val + k.val ∈ Elig d₁ d₂ ∧
               trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
          then (1 : ℝ) else 0) := by
    intro m₁ m₂ y
    set E_cnt := ((Elig d₁ d₂).filter (fun a => hatDec y a ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a))).card
    have hnn1 : 0 ≤ (E_cnt : ℝ) / E_thresh := div_nonneg (Nat.cast_nonneg _) hEth_pos.le
    have hnn2 : 0 ≤ (if M₁' = 1 then (0 : ℝ) else ∑ a : Fin (d / m + 1),
        if a.val ≠ d₁ / m ∧ 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          a.val + k.val ∈ Elig d₁ d₂ ∧ trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
        then (1 : ℝ) else 0) := by split_ifs <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num]
    have hnn3 : 0 ≤ (if M₂' = 1 then (0 : ℝ) else ∑ a : Fin (d / m + 1),
        if a.val ≠ d₂ / m ∧ 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          a.val + k.val ∈ Elig d₁ d₂ ∧ trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
        then (1 : ℝ) else 0) := by split_ifs <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num]
    by_cases hdec : longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ (shiftZ1 z) (shiftZ2 z) y ≠ (m₁.2.1, m₂.2.1)
    · rw [if_pos hdec]
      by_cases hE : E_thresh ≤ (E_cnt : ℝ)
      · have : 1 ≤ (E_cnt : ℝ) / E_thresh := (one_le_div hEth_pos).mpr hE
        linarith
      · push_neg at hE
        -- Check whether a false candidate triggered for user 1 or user 2; if neither, `longBlockDec = (m₁.2.1, m₂.2.1)`!
        by_cases hf1 : M₁' ≠ 1 ∧ ∃ a : Fin (d / m + 1), a.val ≠ d₁ / m ∧
            3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
              a.val + k.val ∈ Elig d₁ d₂ ∧
              trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
        · obtain ⟨h1ne, a, hane, hle⟩ := hf1
          rw [if_neg h1ne]
          have hge1 : (1 : ℝ) ≤ ∑ b : Fin (d / m + 1),
              if b.val ≠ d₁ / m ∧ 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                b.val + k.val ∈ Elig d₁ d₂ ∧ trueLab1 z m₁ d₁ (b.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
              then (1 : ℝ) else 0 := by
            have := Finset.single_le_sum (f := fun b : Fin (d / m + 1) =>
                if b.val ≠ d₁ / m ∧ 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                  b.val + k.val ∈ Elig d₁ d₂ ∧ trueLab1 z m₁ d₁ (b.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
                then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
            simpa [hane, hle] using this
          linarith
        · by_cases hf2 : M₂' ≠ 1 ∧ ∃ a : Fin (d / m + 1), a.val ≠ d₂ / m ∧
              3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                a.val + k.val ∈ Elig d₁ d₂ ∧
                trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
          · obtain ⟨h2ne, a, hane, hle⟩ := hf2
            rw [if_neg h2ne]
            have hge1 : (1 : ℝ) ≤ ∑ b : Fin (d / m + 1),
                if b.val ≠ d₂ / m ∧ 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                  b.val + k.val ∈ Elig d₁ d₂ ∧ trueLab2 z m₂ d₂ (b.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
                then (1 : ℝ) else 0 := by
              have := Finset.single_le_sum (f := fun b : Fin (d / m + 1) =>
                  if b.val ≠ d₂ / m ∧ 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
                    b.val + k.val ∈ Elig d₁ d₂ ∧ trueLab2 z m₂ d₂ (b.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
                  then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
              simpa [hane, hle] using this
            linarith
          · -- Contradiction: `longBlockDec_fst_eq` and `longBlockDec_snd_eq` give `longBlockDec = (m₁.2.1, m₂.2.1)`!
            exfalso; apply hdec; apply Prod.ext
            · have hEh : 6 * (12 * L + 36 + E_cnt) < h := by
                have : (6 : ℝ) * ((12 * L + 36 : ℝ) + (E_cnt : ℝ)) < (h : ℝ) := by linarith
                exact_mod_cast this
              have hEt : 12 * L + 36 + E_cnt ≤ t_err := by
                have : (12 * L + 36 : ℝ) + (E_cnt : ℝ) ≤ (t_err : ℝ) := by linarith
                exact_mod_cast this
              refine longBlockDec_fst_eq hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ (shiftZ1 z) (shiftZ2 z) y
                m₁.2.1 (d₁ / m) (Nat.div_le_div_right hd₁)
                (fun h1 => hpref₁ h1 m₁.2.1) hpack₁ (Elig d₁ d₂) (trueLab1 z m₁ d₁) ?_ ?_ E_cnt ?_ hEh hEt ?_
              · intro k hk
                have he1 := (Finset.mem_filter.mp hk).2.1
                have hbase := (shiftedSym_eq_fkWindowSym_explicit hm hM₁ hd hBm enc₁ x₁₀
                  (C₁ m₁.1) (C₁ m₁.2.1) (C₁ m₁.2.2) (shiftZ1 z) hd₁ he1).1
                -- Show `d₁ / m + k` is in block `1` (curr) of user 1!
                have hblk1 : d₁ + m ≤ (d₁ / m + k.val - L) * m ∧ (d₁ / m + k.val + L + 1) * m ≤ d₁ + B * m := by
                  rcases he1.2.2 with hprev | hcurr | hnext
                  · exfalso
                    have : (d₁ / m + k.val + L + 1) * m ≤ d₁ := hprev.1
                    have : d₁ < (d₁ / m + 1) * m := by
                      have := Nat.div_add_mod' d₁ m; have := Nat.mod_lt d₁ hm; rw [add_mul, one_mul]; omega
                    have : (d₁ / m + 1) * m ≤ (d₁ / m + k.val + L + 1) * m := Nat.mul_le_mul_right m (by omega)
                    omega
                  · exact hcurr
                  · exfalso
                    have : (d₁ / m + k.val - L) * m < d₁ + n := by
                      have : (d₁ / m) * m ≤ d₁ := Nat.div_mul_le_self d₁ m
                      have : k.val * m < B * m := Nat.mul_lt_mul_of_pos_right k.isLt hm
                      have : (d₁ / m + k.val - L) * m ≤ (d₁ / m + k.val) * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
                      rw [add_mul] at this; omega
                    omega
                have hmul : (d₁ / m + k.val - L) * m + (2 * L + 1) * m = (d₁ / m + k.val + L + 1) * m := by
                  rw [← add_mul]; congr 1; have := he1.1; omega
                have hpos : m ≤ (2 * L + 1) * m := Nat.le_mul_of_pos_left m (by omega)
                have hblock_eq : eligBlock m n L d₁ (d₁ / m + k.val) = ⟨1, by omega⟩ := by
                  unfold eligBlock; rw [if_neg (by omega), if_pos ⟨hblk1.1, le_trans hblk1.2 (Nat.add_le_add_left hBm d₁)⟩]
                have hidx_eq : centerIdx d₁ (d₁ / m + k.val) = k := by
                  apply Fin.ext; dsimp only [centerIdx]; rw [dif_pos (by omega)]
                  have := (eligBase_add_eq hm he1.1).1 ⟨hblk1.1, le_trans hblk1.2 (Nat.add_le_add_left hBm d₁)⟩
                  dsimp only; omega
                dsimp only [trueLab1]; rw [hblock_eq, hidx_eq]
              · have hsub : (Finset.univ : Finset (Fin B)).filter (fun k => d₁ / m + k.val ∉ Elig d₁ d₂) ⊆
                    Finset.univ.filter (fun k : Fin B => ¬ isUserElig B m n d L d₁ (d₁ / m + k.val)) ∪
                    Finset.univ.filter (fun k : Fin B => ¬ isUserElig B m n d L d₂ (d₁ / m + k.val)) := by
                  intro k hk
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                    Elig, Finset.mem_range] at hk ⊢
                  by_contra hnot; push_neg at hnot; apply hk
                  refine ⟨?_, hnot.1, hnot.2⟩
                  have hwin := hnot.1.2.1
                  have : d₁ / m + k.val ≤ (n + d) / m :=
                    (Nat.le_div_iff_mul_le hm).mpr (le_trans (Nat.mul_le_mul_right m (by omega)) hwin)
                  omega
                have h1 := card_not_userElig_shift_le hm hBm hnBm hd₁ hd (Nat.div_le_div_right hd₁) hL hB
                have h2 := card_not_userElig_shift_le hm hBm hnBm hd₂ hd (Nat.div_le_div_right hd₁) hL hB
                calc _ ≤ _ := Finset.card_le_card hsub
                  _ ≤ _ := Finset.card_union_le _ _
                  _ ≤ 12 * L + 36 := by omega
              · refine Finset.card_le_card fun a ha => ?_
                simp only [Finset.mem_filter] at ha ⊢
                refine ⟨ha.1, fun heq => ha.2 (congrArg Prod.fst heq)⟩
              · intro h1 a hane
                by_contra hle; push_neg at hle
                exact hf1 ⟨h1, a, hane, hle⟩
            · have hEh : 6 * (12 * L + 36 + E_cnt) < h := by
                have : (6 : ℝ) * ((12 * L + 36 : ℝ) + (E_cnt : ℝ)) < (h : ℝ) := by linarith
                exact_mod_cast this
              have hEt : 12 * L + 36 + E_cnt ≤ t_err := by
                have : (12 * L + 36 : ℝ) + (E_cnt : ℝ) ≤ (t_err : ℝ) := by linarith
                exact_mod_cast this
              refine longBlockDec_snd_eq hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ (shiftZ1 z) (shiftZ2 z) y
                m₂.2.1 (d₂ / m) (Nat.div_le_div_right hd₂)
                (fun h2 => hpref₂ h2 m₂.2.1) hpack₂ (Elig d₁ d₂) (trueLab2 z m₂ d₂) ?_ ?_ E_cnt ?_ hEh hEt ?_
              · intro k hk
                have he2 := (Finset.mem_filter.mp hk).2.2
                have hbase := (shiftedSym_eq_fkWindowSym_explicit hm hM₂ hd hBm enc₂ x₂₀
                  (C₂ m₂.1) (C₂ m₂.2.1) (C₂ m₂.2.2) (shiftZ2 z) hd₂ he2).1
                have hblk2 : d₂ + m ≤ (d₂ / m + k.val - L) * m ∧ (d₂ / m + k.val + L + 1) * m ≤ d₂ + B * m := by
                  rcases he2.2.2 with hprev | hcurr | hnext
                  · exfalso
                    have : (d₂ / m + k.val + L + 1) * m ≤ d₂ := hprev.1
                    have : d₂ < (d₂ / m + 1) * m := by
                      have := Nat.div_add_mod' d₂ m; have := Nat.mod_lt d₂ hm; rw [add_mul, one_mul]; omega
                    have : (d₂ / m + 1) * m ≤ (d₂ / m + k.val + L + 1) * m := Nat.mul_le_mul_right m (by omega)
                    omega
                  · exact hcurr
                  · exfalso
                    have : (d₂ / m + k.val - L) * m < d₂ + n := by
                      have : (d₂ / m) * m ≤ d₂ := Nat.div_mul_le_self d₂ m
                      have : k.val * m < B * m := Nat.mul_lt_mul_of_pos_right k.isLt hm
                      have : (d₂ / m + k.val - L) * m ≤ (d₂ / m + k.val) * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
                      rw [add_mul] at this; omega
                    omega
                have hmul : (d₂ / m + k.val - L) * m + (2 * L + 1) * m = (d₂ / m + k.val + L + 1) * m := by
                  rw [← add_mul]; congr 1; have := he2.1; omega
                have hpos : m ≤ (2 * L + 1) * m := Nat.le_mul_of_pos_left m (by omega)
                have hblock_eq : eligBlock m n L d₂ (d₂ / m + k.val) = ⟨1, by omega⟩ := by
                  unfold eligBlock; rw [if_neg (by omega), if_pos ⟨hblk2.1, le_trans hblk2.2 (Nat.add_le_add_left hBm d₂)⟩]
                have hidx_eq : centerIdx d₂ (d₂ / m + k.val) = k := by
                  apply Fin.ext; dsimp only [centerIdx]; rw [dif_pos (by omega)]
                  have := (eligBase_add_eq hm he2.1).1 ⟨hblk2.1, le_trans hblk2.2 (Nat.add_le_add_left hBm d₂)⟩
                  dsimp only; omega
                dsimp only [trueLab2]; rw [hblock_eq, hidx_eq]
              · have hsub : (Finset.univ : Finset (Fin B)).filter (fun k => d₂ / m + k.val ∉ Elig d₁ d₂) ⊆
                    Finset.univ.filter (fun k : Fin B => ¬ isUserElig B m n d L d₁ (d₂ / m + k.val)) ∪
                    Finset.univ.filter (fun k : Fin B => ¬ isUserElig B m n d L d₂ (d₂ / m + k.val)) := by
                  intro k hk
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                    Elig, Finset.mem_range] at hk ⊢
                  by_contra hnot; push_neg at hnot; apply hk
                  refine ⟨?_, hnot.1, hnot.2⟩
                  have hwin := hnot.1.2.1
                  have : d₂ / m + k.val ≤ (n + d) / m :=
                    (Nat.le_div_iff_mul_le hm).mpr (le_trans (Nat.mul_le_mul_right m (by omega)) hwin)
                  omega
                have h1 := card_not_userElig_shift_le hm hBm hnBm hd₁ hd (Nat.div_le_div_right hd₂) hL hB
                have h2 := card_not_userElig_shift_le hm hBm hnBm hd₂ hd (Nat.div_le_div_right hd₂) hL hB
                calc _ ≤ _ := Finset.card_le_card hsub
                  _ ≤ _ := Finset.card_union_le _ _
                  _ ≤ 12 * L + 36 := by omega
              · refine Finset.card_le_card fun a ha => ?_
                simp only [Finset.mem_filter] at ha ⊢
                refine ⟨ha.1, fun heq => ha.2 (congrArg Prod.snd heq)⟩
              · intro h2 a hane
                by_contra hle; push_neg at hle
                exact hf2 ⟨h2, a, hane, hle⟩
    · rw [if_neg hdec]; linarith
  -- Average `hpointwise` over `(m₁, m₂, y)`!
  have havg_le : ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
      ∑ m₁p : Fin M₁', ∑ m₁c : Fin M₁', ∑ m₁n : Fin M₁',
      ∑ m₂p : Fin M₂', ∑ m₂c : Fin M₂', ∑ m₂n : Fin M₂',
      ∑ y : Fin (n + d) → Y,
        (if longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ (shiftZ1 z) (shiftZ2 z) y ≠ (m₁c, m₂c)
         then (W.power (n + d)).trans
           (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z)) m₁p m₁c m₁n d₁ hd₁ i,
                      shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z)) m₂p m₂c m₂n d₂ hd₂ i)) y
         else 0) ≤
      errSum z d₁ d₂ hd₁ hd₂ / E_thresh + falseProb1 z d₁ d₂ + falseProb2 z d₁ d₂ := by
    -- Rewrite the 6-fold sum as `∑ m₁ : msgTriple1, ∑ m₂ : msgTriple2`
    have h6 : ∀ f : msgTriple1 → msgTriple2 → ℝ,
        ∑ m₁p : Fin M₁', ∑ m₁c : Fin M₁', ∑ m₁n : Fin M₁',
        ∑ m₂p : Fin M₂', ∑ m₂c : Fin M₂', ∑ m₂n : Fin M₂', f (m₁p, m₁c, m₁n) (m₂p, m₂c, m₂n) =
        ∑ m₁ : msgTriple1, ∑ m₂ : msgTriple2, f m₁ m₂ := fun f => by
      simp only [msgTriple1, msgTriple2, Fintype.sum_prod_type]
    rw [h6 (fun m₁ m₂ => ∑ y : Fin (n + d) → Y,
      (if longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ (shiftZ1 z) (shiftZ2 z) y ≠ (m₁.2.1, m₂.2.1)
       then (W.power (n + d)).trans
         (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z)) m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                    shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z)) m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i)) y
       else 0))]
    have hstep : ∀ (m₁ : msgTriple1) (m₂ : msgTriple2),
        ∑ y : Fin (n + d) → Y,
          (if longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ (shiftZ1 z) (shiftZ2 z) y ≠ (m₁.2.1, m₂.2.1)
           then (W.power (n + d)).trans
             (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z)) m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                        shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z)) m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i)) y
           else 0) ≤
        (∑ a ∈ Elig d₁ d₂, ∑ y : Fin (n + d) → Y,
          (W.power (n + d)).trans
            (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z)) m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                       shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z)) m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i)) y *
            (if hatDec y a ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a) then (1 : ℝ) else 0)) / E_thresh +
        (if M₁' = 1 then (0 : ℝ) else
          ∑ a : Fin (d / m + 1),
            if a.val ≠ d₁ / m ∧ 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
              a.val + k.val ∈ Elig d₁ d₂ ∧ trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
            then (1 : ℝ) else 0) +
        (if M₂' = 1 then (0 : ℝ) else
          ∑ a : Fin (d / m + 1),
            if a.val ≠ d₂ / m ∧ 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
              a.val + k.val ∈ Elig d₁ d₂ ∧ trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
            then (1 : ℝ) else 0) := fun m₁ m₂ => by
      let Wp : (Fin (n + d) → Y) → ℝ := fun y =>
        (W.power (n + d)).trans
          (fun i => (shiftedSym hd (fun m => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ m) (shiftZ1 z)) m₁.1 m₁.2.1 m₁.2.2 d₁ hd₁ i,
                     shiftedSym hd (fun m => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ m) (shiftZ2 z)) m₂.1 m₂.2.1 m₂.2.2 d₂ hd₂ i)) y
      have hWp_sum : ∑ y : Fin (n + d) → Y, Wp y = 1 := (W.power (n + d)).sum_one _
      let f1 : ℝ := if M₁' = 1 then (0 : ℝ) else
        ∑ a : Fin (d / m + 1),
          if a.val ≠ d₁ / m ∧
             3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
               a.val + k.val ∈ Elig d₁ d₂ ∧
               trueLab1 z m₁ d₁ (a.val + k.val) ≠ shiftZ1 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
          then (1 : ℝ) else 0
      let f2 : ℝ := if M₂' = 1 then (0 : ℝ) else
        ∑ a : Fin (d / m + 1),
          if a.val ≠ d₂ / m ∧
             3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
               a.val + k.val ∈ Elig d₁ d₂ ∧
               trueLab2 z m₂ d₂ (a.val + k.val) ≠ shiftZ2 z ⟨k.val, by have := k.isLt; omega⟩)).card ≤ h
          then (1 : ℝ) else 0
      calc ∑ y, (if longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ (shiftZ1 z) (shiftZ2 z) y ≠ (m₁.2.1, m₂.2.1) then Wp y else 0)
          = ∑ y, Wp y * (if longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ (shiftZ1 z) (shiftZ2 z) y ≠ (m₁.2.1, m₂.2.1) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        _ ≤ ∑ y, Wp y * (
              (((Elig d₁ d₂).filter (fun a => hatDec y a ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a))).card : ℝ) / E_thresh +
              f1 + f2) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpointwise m₁ m₂ y) ((W.power (n + d)).nonneg _ _)
        _ = (∑ y, Wp y * (((Elig d₁ d₂).filter (fun a => hatDec y a ≠ (trueLab1 z m₁ d₁ a, trueLab2 z m₂ d₂ a))).card : ℝ)) / E_thresh +
            f1 + f2 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hWp_sum, one_mul, ← mul_div_assoc, ← Finset.sum_div]
        _ = _ := by
            congr 3
            simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by
              simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; rfl
    calc _ ≤ ((1 : ℝ) / (((M₁' * M₂' : ℕ) ^ 3 : ℕ) : ℝ)) *
            ∑ m₁ : msgTriple1, ∑ m₂ : msgTriple2, _ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => hstep m₁ m₂) (by positivity)
      _ = errSum z d₁ d₂ hd₁ hd₂ / E_thresh + falseProb1 z d₁ d₂ + falseProb2 z d₁ d₂ := by
          simp only [Finset.sum_add_distrib, mul_add, ← Finset.sum_div]
          congr 1
          · congr 1
            · dsimp only [errSum]; rw [mul_div_assoc]
            · dsimp only [falseProb1]; split_ifs <;> simp
          · dsimp only [falseProb2]; split_ifs <;> simp
  have herr_div : errSum z d₁ d₂ hd₁ hd₂ / E_thresh ≤ ε / 2 :=
    le_trans (div_le_div_of_nonneg_right herr_lt.le hEth_pos.le) hmarkov
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
