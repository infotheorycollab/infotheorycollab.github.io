import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.PeriodSeparation

/-!
# Lemma 2: Inner Product Bound for Staggered Hadamard Partitions

Formalizes Section IV-A, Section IV-C, and Lemma 2 (`lem:bonus`) of
`paper/hamming-weight-square-root/main.tex`:
- Normalizing the first column of an order-`L` Hadamard matrix and deleting it to obtain
  `v_0, ..., v_{L-1} ∈ {±1}^{L-1}` with `⟨v_c, v_c⟩ = L - 1` and `⟨v_c, v_{c'}⟩ = -1` (`c ≠ c'`).
- Constructing the partition sign vector `u_{b mod K} ⊗ v_c` of length `K(L-1)` and period `P = KL`.
- Concatenating `m` staggered partitions with offsets `a_i = ⌊i L / m⌋` and proving
  `c_0(z, j) ≤ 2j - D` for all `z ∈ ℤ` and `1 ≤ j ≤ 2t`.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.HammingWeightSquareRoot

/-! ### 1. Normalized Hadamard Rows and One-Partition Block -/

/-- Delete the first column of an order-`L` Hadamard matrix after normalizing column `0` to `+1`. -/
def normHadamardRow {L : ℕ} (hL : 0 < L) (V : Fin L → Fin L → ℤ) (c : Fin L) : Fin (L - 1) → ℤ :=
  fun col => V c ⟨0, hL⟩ * V c ⟨col.val + 1, by omega⟩

lemma normHadamardRow_sign {L : ℕ} (hL : 0 < L) {V : Fin L → Fin L → ℤ} (hV : IsHadamardMatrix V)
    (c : Fin L) (col : Fin (L - 1)) :
    normHadamardRow hL V c col = 1 ∨ normHadamardRow hL V c col = -1 := by
  unfold normHadamardRow
  rcases hV.1 c ⟨0, hL⟩ with h1 | h1 <;> rcases hV.1 c ⟨col.val + 1, by omega⟩ with h2 | h2 <;>
    simp [h1, h2]

lemma normHadamardRow_dot_self {L : ℕ} (hL : 0 < L) {V : Fin L → Fin L → ℤ}
    (hV : IsHadamardMatrix V) (c : Fin L) :
    ∑ col : Fin (L - 1), normHadamardRow hL V c col * normHadamardRow hL V c col = (L - 1 : ℕ) := by
  have h1 : ∀ col : Fin (L - 1),
      normHadamardRow hL V c col * normHadamardRow hL V c col = 1 := by
    intro col
    rcases normHadamardRow_sign hL hV c col with h | h <;> simp [h]
  simp [h1]

lemma normHadamardRow_dot_ne {L : ℕ} (hL : 0 < L) {V : Fin L → Fin L → ℤ}
    (hV : IsHadamardMatrix V) {c₁ c₂ : Fin L} (hne : c₁ ≠ c₂) :
    ∑ col : Fin (L - 1), normHadamardRow hL V c₁ col * normHadamardRow hL V c₂ col = -1 := by
  -- Full inner product `∑_{col : Fin L} (V c₁ 0 * V c₁ col) * (V c₂ 0 * V c₂ col) = 0`.
  have hfull : ∑ col : Fin L, (V c₁ ⟨0, hL⟩ * V c₁ col) * (V c₂ ⟨0, hL⟩ * V c₂ col) = 0 := by
    have hfactor : ∀ col : Fin L,
        (V c₁ ⟨0, hL⟩ * V c₁ col) * (V c₂ ⟨0, hL⟩ * V c₂ col) =
        (V c₁ ⟨0, hL⟩ * V c₂ ⟨0, hL⟩) * (V c₁ col * V c₂ col) := fun _ => by ring
    simp_rw [hfactor, ← Finset.mul_sum, hV.2 c₁ c₂ hne, mul_zero]
  -- Split off column `0`.
  have hsplit :
      ∑ col : Fin L, (V c₁ ⟨0, hL⟩ * V c₁ col) * (V c₂ ⟨0, hL⟩ * V c₂ col) =
      (V c₁ ⟨0, hL⟩ * V c₁ ⟨0, hL⟩) * (V c₂ ⟨0, hL⟩ * V c₂ ⟨0, hL⟩) +
      ∑ col : Fin (L - 1), normHadamardRow hL V c₁ col * normHadamardRow hL V c₂ col := by
    have hL1 : L = (L - 1) + 1 := by omega
    -- Use `Fin.sum_univ_succ` via an equivalence `Fin L ≃ Option (Fin (L - 1))`.
    let e : Option (Fin (L - 1)) ≃ Fin L :=
      { toFun := fun o => match o with
          | none => ⟨0, hL⟩
          | some col => ⟨col.val + 1, by omega⟩
        invFun := fun col => if h0 : col.val = 0 then none else some ⟨col.val - 1, by omega⟩
        left_inv := fun o => by cases o with | none => simp | some col => simp
        right_inv := fun col => by
          by_cases h0 : col.val = 0
          · ext; simp [h0]
          · ext; simp [h0]; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_option]
    rfl
  have hsq1 : V c₁ ⟨0, hL⟩ * V c₁ ⟨0, hL⟩ = 1 := by
    rcases hV.1 c₁ ⟨0, hL⟩ with h | h <;> simp [h]
  have hsq2 : V c₂ ⟨0, hL⟩ * V c₂ ⟨0, hL⟩ = 1 := by
    rcases hV.1 c₂ ⟨0, hL⟩ with h | h <;> simp [h]
  rw [hsplit, hsq1, hsq2, mul_one] at hfull
  linarith

/-- One-partition sign vector `u_{b mod K} ⊗ v_c` of length `K(L-1)` at index `z ∈ ℤ`
    with offset `a ∈ ℤ`. -/
def partitionVec {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (U : Fin K → Fin K → ℤ) (V : Fin L → Fin L → ℤ) (a z : ℤ) :
    Fin K × Fin (L - 1) → ℤ :=
  fun p =>
    let b : ℤ := (z - a) / (L : ℤ)
    let c : ℕ := ((z - a) % (L : ℤ)).toNat
    let bMod : ℕ := (b % (K : ℤ)).toNat
    have hc : c < L := by
      have hpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
      have hnonneg : 0 ≤ (z - a) % (L : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos)
      have hlt : (z - a) % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos _ hpos
      omega
    have hb : bMod < K := by
      have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
      have hnonneg : 0 ≤ b % (K : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos)
      have hlt : b % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos _ hpos
      omega
    U ⟨bMod, hb⟩ p.1 * normHadamardRow hL V ⟨c, hc⟩ p.2

lemma partitionVec_sign {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    {U : Fin K → Fin K → ℤ} {V : Fin L → Fin L → ℤ}
    (hU : IsHadamardMatrix U) (hV : IsHadamardMatrix V) (a z : ℤ) (p : Fin K × Fin (L - 1)) :
    partitionVec hK hL U V a z p = 1 ∨ partitionVec hK hL U V a z p = -1 := by
  unfold partitionVec
  dsimp only
  rcases hU.1 _ p.1 with h1 | h1 <;> rcases normHadamardRow_sign hL hV _ p.2 with h2 | h2
  · left; rw [h1, h2]; norm_num
  · right; rw [h1, h2]; norm_num
  · right; rw [h1, h2]; norm_num
  · left; rw [h1, h2]; norm_num

/-- Inner product of two one-partition sign vectors at indices `z₁, z₂`. -/
def partitionDot {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (U : Fin K → Fin K → ℤ) (V : Fin L → Fin L → ℤ) (a z₁ z₂ : ℤ) : ℤ :=
  ∑ p : Fin K × Fin (L - 1), partitionVec hK hL U V a z₁ p * partitionVec hK hL U V a z₂ p

/-- Exact evaluation of `partitionDot`:
    - `0` if `b₁ ≢ b₂ (mod K)`;
    - `-K` if `b₁ ≡ b₂ (mod K)` and `c₁ ≠ c₂`;
    - `K * (L - 1)` if `b₁ ≡ b₂ (mod K)` and `c₁ = c₂`. -/
theorem partitionDot_eval {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    {U : Fin K → Fin K → ℤ} {V : Fin L → Fin L → ℤ}
    (hU : IsHadamardMatrix U) (hV : IsHadamardMatrix V) (a z₁ z₂ : ℤ) :
    let b₁ : ℤ := (z₁ - a) / (L : ℤ)
    let b₂ : ℤ := (z₂ - a) / (L : ℤ)
    let c₁ : ℤ := (z₁ - a) % (L : ℤ)
    let c₂ : ℤ := (z₂ - a) % (L : ℤ)
    partitionDot hK hL U V a z₁ z₂ =
      if b₁ % (K : ℤ) ≠ b₂ % (K : ℤ) then 0
      else if c₁ ≠ c₂ then -(K : ℤ)
      else (K : ℤ) * ((L - 1 : ℕ) : ℤ) := by
  intro b₁ b₂ c₁ c₂
  unfold partitionDot partitionVec
  rw [Fintype.sum_prod_type]
  -- Factor the double sum into `(∑ r, U bMod₁ r * U bMod₂ r) * (∑ col, v c₁ col * v c₂ col)`.
  have hfactor : ∀ r : Fin K, ∀ col : Fin (L - 1),
      (U ⟨(b₁ % (K : ℤ)).toNat, by
          have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
          have := Int.emod_nonneg b₁ (ne_of_gt hpos)
          have := Int.emod_lt_of_pos b₁ hpos; omega⟩ r *
        normHadamardRow hL V ⟨c₁.toNat, by
          have hpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
          have := Int.emod_nonneg (z₁ - a) (ne_of_gt hpos)
          have := Int.emod_lt_of_pos (z₁ - a) hpos; omega⟩ col) *
      (U ⟨(b₂ % (K : ℤ)).toNat, by
          have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
          have := Int.emod_nonneg b₂ (ne_of_gt hpos)
          have := Int.emod_lt_of_pos b₂ hpos; omega⟩ r *
        normHadamardRow hL V ⟨c₂.toNat, by
          have hpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
          have := Int.emod_nonneg (z₂ - a) (ne_of_gt hpos)
          have := Int.emod_lt_of_pos (z₂ - a) hpos; omega⟩ col) =
      (U ⟨(b₁ % (K : ℤ)).toNat, by
          have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
          have := Int.emod_nonneg b₁ (ne_of_gt hpos)
          have := Int.emod_lt_of_pos b₁ hpos; omega⟩ r *
        U ⟨(b₂ % (K : ℤ)).toNat, by
          have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
          have := Int.emod_nonneg b₂ (ne_of_gt hpos)
          have := Int.emod_lt_of_pos b₂ hpos; omega⟩ r) *
      (normHadamardRow hL V ⟨c₁.toNat, by
          have hpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
          have := Int.emod_nonneg (z₁ - a) (ne_of_gt hpos)
          have := Int.emod_lt_of_pos (z₁ - a) hpos; omega⟩ col *
        normHadamardRow hL V ⟨c₂.toNat, by
          have hpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
          have := Int.emod_nonneg (z₂ - a) (ne_of_gt hpos)
          have := Int.emod_lt_of_pos (z₂ - a) hpos; omega⟩ col) := fun _ _ => by ring
  dsimp only
  have hsum_eq :
      ∑ r : Fin K, ∑ col : Fin (L - 1),
        (U ⟨(b₁ % (K : ℤ)).toNat, by
            have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
            have := Int.emod_nonneg b₁ (ne_of_gt hpos)
            have := Int.emod_lt_of_pos b₁ hpos; omega⟩ r *
          normHadamardRow hL V ⟨c₁.toNat, by
            have hpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
            have := Int.emod_nonneg (z₁ - a) (ne_of_gt hpos)
            have := Int.emod_lt_of_pos (z₁ - a) hpos; omega⟩ col) *
        (U ⟨(b₂ % (K : ℤ)).toNat, by
            have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
            have := Int.emod_nonneg b₂ (ne_of_gt hpos)
            have := Int.emod_lt_of_pos b₂ hpos; omega⟩ r *
          normHadamardRow hL V ⟨c₂.toNat, by
            have hpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
            have := Int.emod_nonneg (z₂ - a) (ne_of_gt hpos)
            have := Int.emod_lt_of_pos (z₂ - a) hpos; omega⟩ col) =
      (∑ r : Fin K,
        U ⟨(b₁ % (K : ℤ)).toNat, by
            have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
            have := Int.emod_nonneg b₁ (ne_of_gt hpos)
            have := Int.emod_lt_of_pos b₁ hpos; omega⟩ r *
        U ⟨(b₂ % (K : ℤ)).toNat, by
            have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
            have := Int.emod_nonneg b₂ (ne_of_gt hpos)
            have := Int.emod_lt_of_pos b₂ hpos; omega⟩ r) *
      (∑ col : Fin (L - 1),
        normHadamardRow hL V ⟨c₁.toNat, by
            have hpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
            have := Int.emod_nonneg (z₁ - a) (ne_of_gt hpos)
            have := Int.emod_lt_of_pos (z₁ - a) hpos; omega⟩ col *
        normHadamardRow hL V ⟨c₂.toNat, by
            have hpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
            have := Int.emod_nonneg (z₂ - a) (ne_of_gt hpos)
            have := Int.emod_lt_of_pos (z₂ - a) hpos; omega⟩ col) := by
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum_eq]
  have hb1_nonneg : 0 ≤ b₁ % (K : ℤ) := Int.emod_nonneg _ (ne_of_gt (Nat.cast_pos.mpr hK))
  have hb2_nonneg : 0 ≤ b₂ % (K : ℤ) := Int.emod_nonneg _ (ne_of_gt (Nat.cast_pos.mpr hK))
  have hc1_nonneg : 0 ≤ c₁ := Int.emod_nonneg _ (ne_of_gt (Nat.cast_pos.mpr hL))
  have hc2_nonneg : 0 ≤ c₂ := Int.emod_nonneg _ (ne_of_gt (Nat.cast_pos.mpr hL))
  have hb1_lt : (b₁ % (K : ℤ)).toNat < K := by
    have := Int.emod_lt_of_pos b₁ (Nat.cast_pos.mpr hK); omega
  have hb2_lt : (b₂ % (K : ℤ)).toNat < K := by
    have := Int.emod_lt_of_pos b₂ (Nat.cast_pos.mpr hK); omega
  have hc1_lt : c₁.toNat < L := by
    have := Int.emod_lt_of_pos (z₁ - a) (Nat.cast_pos.mpr hL); omega
  have hc2_lt : c₂.toNat < L := by
    have := Int.emod_lt_of_pos (z₂ - a) (Nat.cast_pos.mpr hL); omega
  by_cases hb : b₁ % (K : ℤ) ≠ b₂ % (K : ℤ)
  · rw [if_pos hb]
    have hne : (⟨(b₁ % (K : ℤ)).toNat, hb1_lt⟩ : Fin K) ≠ ⟨(b₂ % (K : ℤ)).toNat, hb2_lt⟩ := by
      intro heq; apply hb
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    rw [hU.2 _ _ hne, zero_mul]
  · rw [if_neg hb]
    have hbeq : (⟨(b₁ % (K : ℤ)).toNat, hb1_lt⟩ : Fin K) = ⟨(b₂ % (K : ℤ)).toNat, hb2_lt⟩ := by
      ext; dsimp only; omega
    rw [hbeq, hU.row_dot_self]
    by_cases hc : c₁ ≠ c₂
    · rw [if_pos hc]
      have hne : (⟨c₁.toNat, hc1_lt⟩ : Fin L) ≠ ⟨c₂.toNat, hc2_lt⟩ := by
        intro heq; apply hc
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      rw [normHadamardRow_dot_ne hL hV hne]; ring
    · rw [if_neg hc]
      have hceq : (⟨c₁.toNat, hc1_lt⟩ : Fin L) = ⟨c₂.toNat, hc2_lt⟩ := by
        ext; dsimp only; omega
      rw [hceq, normHadamardRow_dot_self hL hV]

/-- Periodicity condition: `b₁ ≡ b₂ (mod K) ∧ c₁ = c₂` iff `(L * K) ∣ j` when `z₂ = z₁ + j`. -/
lemma partition_collision_iff {K L j : ℕ} (hK : 0 < K) (hL : 0 < L) (a z : ℤ) :
    (((z - a) / (L : ℤ)) % (K : ℤ) = (((z + (j : ℤ)) - a) / (L : ℤ)) % (K : ℤ) ∧
      (z - a) % (L : ℤ) = ((z + (j : ℤ)) - a) % (L : ℤ)) ↔
    (L * K) ∣ j := by
  have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
  have hKpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
  constructor
  · rintro ⟨hb, hc⟩
    -- Write `z - a = L * b₁ + c₁` and `z + j - a = L * b₂ + c₂`.
    have h1 := Int.mul_ediv_add_emod (z - a) (L : ℤ)
    have h2 := Int.mul_ediv_add_emod (z + (j : ℤ) - a) (L : ℤ)
    have hdiff : (j : ℤ) = (L : ℤ) * (((z + (j : ℤ) - a) / (L : ℤ)) - ((z - a) / (L : ℤ))) := by
      linarith
    have hKdiv : (K : ℤ) ∣ (((z + (j : ℤ) - a) / (L : ℤ)) - ((z - a) / (L : ℤ))) := by
      rw [Int.dvd_iff_emod_eq_zero]
      have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hb.symm
      exact hsub
    rcases hKdiv with ⟨q, hq⟩
    have hj_eq : (j : ℤ) = ((L * K : ℕ) : ℤ) * q := by
      push_cast; rw [hdiff, hq]; ring
    have hLK_pos : (0 : ℤ) < ((L * K : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hL hK
    have hj_nonneg : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
    have hq_nonneg : 0 ≤ q := by nlinarith
    refine ⟨q.toNat, ?_⟩
    have : (j : ℤ) = ((L * K * q.toNat : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg hq_nonneg]; exact hj_eq
    exact_mod_cast this
  · rintro ⟨q, hq⟩
    have hj_z : (j : ℤ) = (L : ℤ) * ((K : ℤ) * (q : ℤ)) := by
      have := congrArg (Nat.cast (R := ℤ)) hq
      push_cast at this; linarith
    have hza : z + (j : ℤ) - a = (z - a) + (L : ℤ) * ((K : ℤ) * (q : ℤ)) := by linarith
    rw [hza]
    constructor
    · rw [Int.add_mul_ediv_left _ _ (ne_of_gt hLpos), Int.add_mul_emod_self_left]
    · rw [Int.add_mul_emod_self_left]

lemma partitionDot_le_zero_of_not_dvd {K L j : ℕ} (hK : 0 < K) (hL : 0 < L)
    {U : Fin K → Fin K → ℤ} {V : Fin L → Fin L → ℤ}
    (hU : IsHadamardMatrix U) (hV : IsHadamardMatrix V) (a z : ℤ)
    (hndvd : ¬ (L * K) ∣ j) :
    partitionDot hK hL U V a z (z + (j : ℤ)) ≤ 0 := by
  rw [partitionDot_eval hK hL hU hV]
  split_ifs with hb hc
  · exact le_rfl
  · omega
  · exfalso; apply hndvd
    rw [← partition_collision_iff hK hL a z]
    exact ⟨not_not.mp hb, not_not.mp hc⟩

lemma partitionDot_eq_neg_K_of_same_interval {K L j : ℕ} (hK : 0 < K) (hL : 0 < L)
    {U : Fin K → Fin K → ℤ} {V : Fin L → Fin L → ℤ}
    (hU : IsHadamardMatrix U) (hV : IsHadamardMatrix V) (a z : ℤ)
    (hj1 : 1 ≤ j) (hjL : j < L)
    (hsame : (z - a) / (L : ℤ) = (z + (j : ℤ) - a) / (L : ℤ)) :
    partitionDot hK hL U V a z (z + (j : ℤ)) = -(K : ℤ) := by
  rw [partitionDot_eval hK hL hU hV]
  have hb : ¬ ((z - a) / (L : ℤ)) % (K : ℤ) ≠ ((z + (j : ℤ) - a) / (L : ℤ)) % (K : ℤ) := by
    rw [hsame]; exact not_not.mpr rfl
  have hc : (z - a) % (L : ℤ) ≠ (z + (j : ℤ) - a) % (L : ℤ) := by
    intro heq
    have h1 := Int.mul_ediv_add_emod (z - a) (L : ℤ)
    have h2 := Int.mul_ediv_add_emod (z + (j : ℤ) - a) (L : ℤ)
    rw [hsame, heq] at h1
    omega
  rw [if_neg hb, if_pos hc]

/-! ### 2. Boundary Counting for Staggered Offsets `a_i = ⌊i L / m⌋` -/

/-- Staggered offset `a_i = ⌊i L / m⌋` as an integer. -/
def staggeredOffset (m L i : ℕ) : ℤ := ((i * L / m : ℕ) : ℤ)

/-- For `1 ≤ j < L`, the number of staggered partitions `i ∈ Fin m` in which `z` and `z + j`
    lie in different `L`-intervals is at most `m * j / L + 1` (in `ℝ`). -/
lemma staggered_boundary_count {m L j : ℕ} (hm : 0 < m) (hL : 0 < L) (hjL : j < L) (z : ℤ) :
    ((Finset.univ.filter (fun i : Fin m =>
        (z - staggeredOffset m L i.val) / (L : ℤ) ≠
        (z + (j : ℤ) - staggeredOffset m L i.val) / (L : ℤ))).card : ℝ) ≤
      (m : ℝ) * (j : ℝ) / (L : ℝ) + 1 := by
  let S := Finset.univ.filter (fun i : Fin m =>
    (z - staggeredOffset m L i.val) / (L : ℤ) ≠
    (z + (j : ℤ) - staggeredOffset m L i.val) / (L : ℤ))
  -- For each `i ∈ S`, let `q_i = (z + j - a_i) / L` and map `i ↦ b_i = q_i * m + i ∈ ℤ`.
  -- We show `i ↦ b_i` is injective and `b_i` satisfies `m * (z + 1) ≤ b_i * L < m * (z + j + 1)`.
  let f : Fin m → ℤ := fun i =>
    ((z + (j : ℤ) - staggeredOffset m L i.val) / (L : ℤ)) * (m : ℤ) + (i.val : ℤ)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    have hmod : f i₁ % (m : ℤ) = f i₂ % (m : ℤ) := congrArg (· % (m : ℤ)) h
    dsimp [f] at hmod
    rw [Int.mul_add_emod_self_right, Int.mul_add_emod_self_right] at hmod
    have h1 : (i₁.val : ℤ) % (m : ℤ) = (i₁.val : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i₁.isLt)
    have h2 : (i₂.val : ℤ) % (m : ℤ) = (i₂.val : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i₂.isLt)
    rw [h1, h2] at hmod
    exact Fin.ext (by exact_mod_cast hmod)
  have hf_range : ∀ i ∈ S,
      (m : ℤ) * (z + 1) ≤ f i * (L : ℤ) ∧ f i * (L : ℤ) < (m : ℤ) * (z + (j : ℤ) + 1) := by
    intro i hi
    have hne : (z - staggeredOffset m L i.val) / (L : ℤ) ≠
        (z + (j : ℤ) - staggeredOffset m L i.val) / (L : ℤ) := (Finset.mem_filter.mp hi).2
    let a : ℤ := staggeredOffset m L i.val
    let q₁ : ℤ := (z - a) / (L : ℤ)
    let q₂ : ℤ := (z + (j : ℤ) - a) / (L : ℤ)
    have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
    have hmpos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    -- Since `0 ≤ j < L`, `q₁ ≤ q₂ ≤ q₁ + 1`, and `q₁ ≠ q₂` forces `q₂ = q₁ + 1`.
    have h1 := Int.mul_ediv_add_emod (z - a) (L : ℤ)
    have h1_lo : 0 ≤ (z - a) % (L : ℤ) := Int.emod_nonneg _ (ne_of_gt hLpos)
    have h1_hi : (z - a) % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos _ hLpos
    have h2 := Int.mul_ediv_add_emod (z + (j : ℤ) - a) (L : ℤ)
    have h2_lo : 0 ≤ (z + (j : ℤ) - a) % (L : ℤ) := Int.emod_nonneg _ (ne_of_gt hLpos)
    have h2_hi : (z + (j : ℤ) - a) % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos _ hLpos
    -- Therefore `z < a + q₂ * L ≤ z + j`.
    have hq_lt : q₁ < q₂ := by
      have hle : q₁ ≤ q₂ := Int.ediv_le_ediv hLpos (by omega)
      exact lt_of_le_of_ne hle hne
    have hboundary_lo : z + 1 ≤ a + q₂ * (L : ℤ) := by nlinarith
    have hboundary_hi : a + q₂ * (L : ℤ) ≤ z + (j : ℤ) := by nlinarith
    -- Now `a = ⌊i * L / m⌋`, so `m * a ≤ i * L < m * (a + 1)`.
    have ha_lo : (m : ℤ) * a ≤ (i.val : ℤ) * (L : ℤ) := by
      unfold a staggeredOffset
      have hdiv : m * (i.val * L / m) ≤ i.val * L := Nat.mul_div_le (i.val * L) m
      exact_mod_cast hdiv
    have ha_hi : (i.val : ℤ) * (L : ℤ) < (m : ℤ) * (a + 1) := by
      unfold a staggeredOffset
      have hdiv := Nat.div_add_mod (i.val * L) m
      have hmod := Nat.mod_lt (i.val * L) hm
      have : i.val * L < m * (i.val * L / m + 1) := by nlinarith
      exact_mod_cast this
    have hf_eq : f i * (L : ℤ) = (m : ℤ) * (q₂ * (L : ℤ)) + (i.val : ℤ) * (L : ℤ) := by
      dsimp [f, q₂, a]; ring
    constructor
    · nlinarith
    · nlinarith
  -- If `S` is empty, `0 ≤ m * j / L + 1` trivially.
  by_cases hSne : S.Nonempty
  · let T := S.image f
    have hTne : T.Nonempty := hSne.image f
    let bMin := T.min' hTne
    let bMax := T.max' hTne
    have hbMin_mem : bMin ∈ T := Finset.min'_mem T hTne
    have hbMax_mem : bMax ∈ T := Finset.max'_mem T hTne
    rcases Finset.mem_image.mp hbMin_mem with ⟨iMin, hiMin, hbiMin⟩
    rcases Finset.mem_image.mp hbMax_mem with ⟨iMax, hiMax, hbiMax⟩
    have hlo := (hf_range iMin hiMin).1
    have hhi := (hf_range iMax hiMax).2
    rw [hbiMin] at hlo
    rw [hbiMax] at hhi
    -- `T ⊆ Finset.Icc bMin bMax`, so `S.card = T.card ≤ (bMax - bMin + 1)`.
    have hsub : T ⊆ Finset.Icc bMin bMax := fun b hb =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le T b hb, Finset.le_max' T b hb⟩
    have hcard_le : (S.card : ℤ) ≤ bMax - bMin + 1 := by
      have h1 : S.card = T.card := (Finset.card_image_of_injective S hf_inj).symm
      have h2 : T.card ≤ (Finset.Icc bMin bMax).card := Finset.card_le_card hsub
      have hb_le : bMin ≤ bMax := Finset.min'_le T bMax hbMax_mem
      have h3 : ((Finset.Icc bMin bMax).card : ℤ) = bMax - bMin + 1 := by
        rw [Int.card_Icc]
        omega
      omega
    have hdiff_lt : (bMax - bMin) * (L : ℤ) < (m : ℤ) * (j : ℤ) := by nlinarith
    have hdiff_r : ((bMax - bMin : ℤ) : ℝ) * (L : ℝ) ≤ (m : ℝ) * (j : ℝ) := by
      exact_mod_cast le_of_lt hdiff_lt
    have hLpos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hdiv : ((bMax - bMin : ℤ) : ℝ) ≤ (m : ℝ) * (j : ℝ) / (L : ℝ) :=
      (le_div_iff₀ hLpos_r).mpr hdiff_r
    have hcard_r : (S.card : ℝ) ≤ ((bMax - bMin : ℤ) : ℝ) + 1 := by
      have := Int.cast_le (R := ℝ).mpr hcard_le
      push_cast at this ⊢; exact this
    linarith
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    change (S.card : ℝ) ≤ _
    rw [hS0, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### 3. Concatenated Staggered Partitions and Lemma 2 (`lem:bonus`) -/

/-- Total inner product `c_0(z, j)` of the `m` staggered Hadamard blocks at indices `z` and `z + j`. -/
def staggeredDot {m L : ℕ} (hL : 0 < L) {K : Fin m → ℕ} (hK : ∀ i, 0 < K i)
    (U : ∀ i : Fin m, Fin (K i) → Fin (K i) → ℤ) (V : Fin L → Fin L → ℤ) (z : ℤ) (j : ℕ) : ℤ :=
  ∑ i : Fin m, partitionDot (hK i) hL (U i) V (staggeredOffset m L i.val) z (z + (j : ℤ))

/-- Target saving `D = ⌊min((m - 1) K_*, 2 L (1 - 1 / m))⌋`. -/
def targetSaving (m L K_star : ℕ) : ℕ :=
  Nat.floor (min (((m - 1) * K_star : ℕ) : ℝ) (2 * (L : ℝ) * (1 - 1 / (m : ℝ))))

/-- **Lemma 2 (`lem:bonus`, Parametric Form):**
    Given `m ≥ 2`, `L ≥ 1`, Hadamard matrices `U_i` (order `K_i ≥ K_*`) and `V` (order `L`),
    assuming no integer `1 ≤ j ≤ 2t` is divisible by two distinct periods `L K_i` and
    `D ≤ L K_*`, we have `c_0(z, j) ≤ 2j - D` for all `z ∈ ℤ` and `1 ≤ j ≤ 2t`. -/
theorem lemma2_inner_product_bound {t m L K_star : ℕ} (hm : 2 ≤ m) (hL : 0 < L)
    {K : Fin m → ℕ} (hK_pos : ∀ i, 0 < K i) (hK_ge : ∀ i, K_star ≤ K i)
    (U : ∀ i : Fin m, Fin (K i) → Fin (K i) → ℤ) (hU : ∀ i, IsHadamardMatrix (U i))
    (V : Fin L → Fin L → ℤ) (hV : IsHadamardMatrix V)
    (hsep : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * t → ∀ i₁ i₂ : Fin m,
      L * K i₁ ∣ j → L * K i₂ ∣ j → i₁ = i₂)
    (hPmin_ge_D : targetSaving m L K_star ≤ L * K_star) :
    ∀ z : ℤ, ∀ j : ℕ, 1 ≤ j → j ≤ 2 * t →
      staggeredDot hL hK_pos U V z j ≤ 2 * (j : ℤ) - (targetSaving m L K_star : ℤ) := by
  intro z j hj1 hj2t
  let D : ℕ := targetSaving m L K_star
  have hm_pos : 0 < m := by omega
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmin_nonneg : 0 ≤ min (((m - 1) * K_star : ℕ) : ℝ) (2 * (L : ℝ) * (1 - 1 / (m : ℝ))) := by
    apply le_min (Nat.cast_nonneg _)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hdiv : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (le_of_lt hm_pos_r)
    nlinarith
  have hD_le_min : (D : ℝ) ≤ min (((m - 1) * K_star : ℕ) : ℝ) (2 * (L : ℝ) * (1 - 1 / (m : ℝ))) :=
    Nat.floor_le hmin_nonneg
  have hD_le_mK : (D : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (K_star : ℝ) := by
    have := le_trans hD_le_min (min_le_left _ _)
    push_cast at this; exact this
  have hD_le_2L : (D : ℝ) ≤ 2 * (L : ℝ) * (1 - 1 / (m : ℝ)) :=
    le_trans hD_le_min (min_le_right _ _)
  -- Split into three cases: (1) `j < L`, (2) `L ≤ j` and no `P_i ∣ j`, (3) some `P_{i₀} ∣ j`.
  by_cases hjL : j < L
  · -- Case 1: `1 ≤ j < L`. No `L * K_i` divides `j`.
    have hndvd : ∀ i : Fin m, ¬ (L * K i) ∣ j := by
      intro i hdvd
      have hle : L * K i ≤ j := Nat.le_of_dvd (by omega) hdvd
      have hKi1 : 1 ≤ K i := hK_pos i
      nlinarith
    -- Every partition has `partitionDot ≤ 0`, and partitions with same interval have `= -K_i ≤ -K_*`.
    let S_bad := Finset.univ.filter (fun i : Fin m =>
      (z - staggeredOffset m L i.val) / (L : ℤ) ≠
      (z + (j : ℤ) - staggeredOffset m L i.val) / (L : ℤ))
    have hdot_le : ∀ i : Fin m,
        partitionDot (hK_pos i) hL (U i) V (staggeredOffset m L i.val) z (z + (j : ℤ)) ≤
          if i ∈ S_bad then 0 else -(K_star : ℤ) := by
      intro i
      by_cases hi : i ∈ S_bad
      · rw [if_pos hi]
        exact partitionDot_le_zero_of_not_dvd (hK_pos i) hL (hU i) hV _ z (hndvd i)
      · rw [if_neg hi]
        have hsame : (z - staggeredOffset m L i.val) / (L : ℤ) =
            (z + (j : ℤ) - staggeredOffset m L i.val) / (L : ℤ) := by
          simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          exact hi
        rw [partitionDot_eq_neg_K_of_same_interval (hK_pos i) hL (hU i) hV _ z hj1 hjL hsame]
        have := hK_ge i; omega
    have hsum_le : staggeredDot hL hK_pos U V z j ≤
        -((m - S_bad.card : ℕ) : ℤ) * (K_star : ℤ) := by
      unfold staggeredDot
      calc ∑ i : Fin m, partitionDot (hK_pos i) hL (U i) V (staggeredOffset m L i.val) z (z + (j : ℤ))
          ≤ ∑ i : Fin m, (if i ∈ S_bad then (0 : ℤ) else -(K_star : ℤ)) :=
            Finset.sum_le_sum (fun i _ => hdot_le i)
        _ = ∑ i ∈ S_badᶜ, (-(K_star : ℤ)) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
            congr 1; ext i; simp
        _ = (S_badᶜ.card : ℤ) * (-(K_star : ℤ)) := by simp
        _ = -((m - S_bad.card : ℕ) : ℤ) * (K_star : ℤ) := by
            have hc : S_badᶜ.card = m - S_bad.card := by
              rw [Finset.card_compl, Fintype.card_fin]
            rw [hc]; ring
    -- Lift to `ℝ` and use `staggered_boundary_count`.
    have hbad_le := staggered_boundary_count hm_pos hL hjL z
    have hsum_r : (staggeredDot hL hK_pos U V z j : ℝ) ≤
        -((m : ℝ) - (S_bad.card : ℝ)) * (K_star : ℝ) := by
      have hcard_le_m : S_bad.card ≤ m := by
        calc S_bad.card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = m := by simp
      have h1 : (staggeredDot hL hK_pos U V z j : ℝ) ≤
          -((m - S_bad.card : ℕ) : ℝ) * (K_star : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr hsum_le
        push_cast at this; exact this
      have h2 : ((m - S_bad.card : ℕ) : ℝ) = (m : ℝ) - (S_bad.card : ℝ) :=
        Nat.cast_sub hcard_le_m
      rw [h2] at h1
      linarith
    have hneg_c0 : (staggeredDot hL hK_pos U V z j : ℝ) ≤ 0 := by
      have hcard_le_m : (S_bad.card : ℝ) ≤ (m : ℝ) := by
        have : S_bad.card ≤ m := by
          calc S_bad.card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = m := by simp
        exact_mod_cast this
      nlinarith [Nat.cast_nonneg (α := ℝ) K_star]
    -- Compare on `[0, L(1 - 1/m)]` vs `(L(1 - 1/m), L)`.
    suffices hreal : (staggeredDot hL hK_pos U V z j : ℝ) ≤ 2 * (j : ℝ) - (D : ℝ) by
      exact_mod_cast hreal
    by_cases hj_mid : (j : ℝ) ≤ (L : ℝ) * (1 - 1 / (m : ℝ))
    · -- Linear interpolation on `[0, L(1 - 1/m)]`.
      have hbound1 : (staggeredDot hL hK_pos U V z j : ℝ) ≤
          -(K_star : ℝ) * ((m : ℝ) - 1 - (m : ℝ) * (j : ℝ) / (L : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) K_star]
      let L' : ℝ := (L : ℝ) * (1 - 1 / (m : ℝ))
      have hL'_pos : 0 < L' := by
        have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : 1 / (m : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm2_r
        dsimp [L']; nlinarith
      let θ : ℝ := (j : ℝ) / L'
      have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg j) (le_of_lt hL'_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hL'_pos).mpr hj_mid
      have hlin_id : (m : ℝ) - 1 - (m : ℝ) * (j : ℝ) / (L : ℝ) = (1 - θ) * ((m - 1 : ℕ) : ℝ) := by
        have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hm1]
        have h1m_pos : 0 < 1 - 1 / (m : ℝ) := by
          have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have : 1 / (m : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm2_r
          linarith
        have h1m_ne : 1 - 1 / (m : ℝ) ≠ 0 := ne_of_gt h1m_pos
        have hmul_m : (m : ℝ) * (1 - 1 / (m : ℝ)) = (m : ℝ) - 1 := by
          field_simp [ne_of_gt hm_pos_r]
        have hθ_mul : θ * ((m : ℝ) - 1) = (m : ℝ) * (j : ℝ) / (L : ℝ) := by
          dsimp [θ, L']
          rw [← hmul_m]
          field_simp [ne_of_gt hm_pos_r, ne_of_gt hL_pos_r, h1m_ne]
          have hm_sub_ne : (m : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          exact div_self hm_sub_ne
        linarith
      have hterm1 : (1 - θ) * (D : ℝ) ≤ (K_star : ℝ) * ((m : ℝ) - 1 - (m : ℝ) * (j : ℝ) / (L : ℝ)) := by
        rw [hlin_id]
        have : (1 - θ) * (D : ℝ) ≤ (1 - θ) * (((m - 1 : ℕ) : ℝ) * (K_star : ℝ)) :=
          mul_le_mul_of_nonneg_left hD_le_mK (by linarith)
        linarith
      have hterm2 : (D : ℝ) - 2 * (j : ℝ) ≤ (1 - θ) * (D : ℝ) := by
        have hj_eq : (j : ℝ) = θ * L' := by dsimp [θ]; field_simp [ne_of_gt hL'_pos]
        have hD_le_2L' : (D : ℝ) ≤ 2 * L' := by dsimp [L']; linarith [hD_le_2L]
        rw [hj_eq]; nlinarith
      linarith
    · -- `(j : ℝ) > L * (1 - 1/m)`, so `2 j - D ≥ 0 ≥ c_0(z, j)`.
      push_neg at hj_mid
      linarith
  · -- Case 2 & 3: `L ≤ j ≤ 2t`.
    by_cases hex : ∃ i₀ : Fin m, L * K i₀ ∣ j
    · -- Case 3: Exactly one `i₀` has `L * K i₀ ∣ j`.
      rcases hex with ⟨i₀, hi₀⟩
      have hother : ∀ i : Fin m, i ≠ i₀ →
          partitionDot (hK_pos i) hL (U i) V (staggeredOffset m L i.val) z (z + (j : ℤ)) ≤ 0 := by
        intro i hne
        apply partitionDot_le_zero_of_not_dvd (hK_pos i) hL (hU i) hV _ z
        intro hdvd
        exact hne (hsep j hj1 hj2t i i₀ hdvd hi₀)
      have hi₀_le : partitionDot (hK_pos i₀) hL (U i₀) V (staggeredOffset m L i₀.val) z (z + (j : ℤ)) ≤
          ((L * K i₀ : ℕ) : ℤ) := by
        rw [partitionDot_eval (hK_pos i₀) hL (hU i₀) hV]
        split_ifs
        · exact Nat.cast_nonneg _
        · omega
        · have h1 : K i₀ * (L - 1) ≤ L * K i₀ := by
            rw [Nat.mul_comm (K i₀)]; exact Nat.mul_le_mul_right _ (Nat.sub_le L 1)
          have : (K i₀ : ℤ) * ((L - 1 : ℕ) : ℤ) ≤ ((L * K i₀ : ℕ) : ℤ) := by exact_mod_cast h1
          exact this
      have hsum_le_i0 : staggeredDot hL hK_pos U V z j ≤ ((L * K i₀ : ℕ) : ℤ) := by
        unfold staggeredDot
        calc ∑ i : Fin m, partitionDot (hK_pos i) hL (U i) V (staggeredOffset m L i.val) z (z + (j : ℤ))
            ≤ ∑ i : Fin m, if i = i₀ then ((L * K i₀ : ℕ) : ℤ) else 0 := by
              apply Finset.sum_le_sum; intro i _
              split_ifs with h
              · subst h; exact hi₀_le
              · exact hother i h
          _ = ((L * K i₀ : ℕ) : ℤ) := by simp
      have hPi0_le_j : L * K i₀ ≤ j := Nat.le_of_dvd (by omega) hi₀
      have hD_le_j : D ≤ j := le_trans hPmin_ge_D (le_trans (Nat.mul_le_mul_left L (hK_ge i₀)) hPi0_le_j)
      omega
    · -- Case 2: No `L * K_i` divides `j`, and `j ≥ L`.
      push_neg at hex
      have hsum_le0 : staggeredDot hL hK_pos U V z j ≤ 0 := by
        unfold staggeredDot
        apply Finset.sum_nonpos; intro i _
        exact partitionDot_le_zero_of_not_dvd (hK_pos i) hL (hU i) hV _ z (hex i)
      have hD_le_2j : (D : ℝ) ≤ 2 * (j : ℝ) := by
        have h1 : (L : ℝ) * (1 - 1 / (m : ℝ)) ≤ (L : ℝ) := by
          have : 0 ≤ 1 / (m : ℝ) := by positivity
          nlinarith
        have h2 : (L : ℝ) ≤ (j : ℝ) := by exact_mod_cast (not_lt.mp hjL)
        linarith
      have hD_le_2j_z : (D : ℤ) ≤ 2 * (j : ℤ) := by exact_mod_cast hD_le_2j
      omega

end InfoTheory.PaperProofs.HammingWeightSquareRoot
