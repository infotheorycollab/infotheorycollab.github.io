import Mathlib

open scoped BigOperators

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Section 5.2: Exact Schur-Triple Extremality Within Conditioned Linear Hashes
    (Proposition 2) -/

/-- Dyadic floor `p(a) = 2^(-⌈log_2(1/a)⌉)` for `a ∈ (0, 1]`, and `0` for `a ≤ 0`. -/
noncomputable def pDyadic (a : ℝ) : ℝ :=
  if a ≤ 0 then 0 else (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 (1 / a))))

/-- Schur-triple extremal function `T(a) = p(a)^2 + 3(a - p(a))^2` for `a > 0`, `T(0) = 0`. -/
noncomputable def schurT (a : ℝ) : ℝ :=
  if a ≤ 0 then 0 else (pDyadic a) ^ 2 + 3 * (a - pDyadic a) ^ 2

lemma pDyadic_pos {a : ℝ} (ha : 0 < a) : 0 < pDyadic a := by
  unfold pDyadic
  rw [if_neg (not_le.mpr ha)]
  positivity

lemma pDyadic_bounds {a : ℝ} (ha0 : 0 < a) :
    a / 2 < pDyadic a ∧ pDyadic a ≤ a := by
  unfold pDyadic
  rw [if_neg (not_le.mpr ha0)]
  set c : ℤ := Int.ceil (Real.logb 2 (1 / a))
  have hc_ge : Real.logb 2 (1 / a) ≤ (c : ℝ) := Int.le_ceil _
  have hc_lt : (c : ℝ) < Real.logb 2 (1 / a) + 1 := Int.ceil_lt_add_one _
  have h1a : 0 < 1 / a := div_pos one_pos ha0
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog : (2 : ℝ) ^ (Real.logb 2 (1 / a)) = 1 / a := Real.rpow_logb (by norm_num) (by norm_num) h1a
  have hle : 1 / a ≤ (2 : ℝ) ^ c := by
    rw [← hlog, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le h2_gt1.le hc_ge
  have hlt : (2 : ℝ) ^ c < 2 / a := by
    have h2 : (2 : ℝ) ^ (Real.logb 2 (1 / a) + 1) = 2 / a := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hlog, Real.rpow_one]; ring
    rw [← h2, ← Real.rpow_intCast]
    exact Real.rpow_lt_rpow_of_exponent_lt h2_gt1 hc_lt
  rw [zpow_neg]
  constructor
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm ((2 : ℝ) ^ c)⁻¹,
        ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right hlt ha0
    rw [div_mul_cancel₀ _ ha0.ne'] at this
    linarith
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hle ha0.le
    rw [div_mul_cancel₀ _ ha0.ne'] at this
    linarith

lemma pDyadic_eq_zpow_of_interval {a : ℝ} {j : ℤ}
    (hlo : (2 : ℝ) ^ j ≤ a) (hhi : a < (2 : ℝ) ^ (j + 1)) :
    pDyadic a = (2 : ℝ) ^ j := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hlo
  unfold pDyadic
  rw [if_neg (not_le.mpr ha0)]
  have h1 : (2 : ℝ) ^ (-(j + 1)) < 1 / a := by
    rw [zpow_neg, one_div]
    exact inv_strictAnti₀ ha0 hhi
  have h2 : 1 / a ≤ (2 : ℝ) ^ (-j) := by
    rw [zpow_neg, one_div]
    exact inv_anti₀ (by positivity) hlo
  have hlog1 : (-(j + 1) : ℝ) < Real.logb 2 (1 / a) := by
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at this
    exact_mod_cast this
  have hlog2 : Real.logb 2 (1 / a) ≤ (-j : ℝ) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
    rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at this
    exact_mod_cast this
  have hceil : Int.ceil (Real.logb 2 (1 / a)) = -j := by
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith, hlog2⟩
  rw [hceil, neg_neg]

lemma pDyadic_of_pow_two (j : ℤ) : pDyadic ((2 : ℝ) ^ j) = (2 : ℝ) ^ j := by
  have ha0 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  unfold pDyadic
  rw [if_neg (not_le.mpr ha0)]
  have h1 : 1 / (2 : ℝ) ^ j = (2 : ℝ) ^ ((-j : ℤ) : ℝ) := by
    rw [one_div, ← zpow_neg, Real.rpow_intCast]
  rw [h1, Real.logb_rpow (by norm_num) (by norm_num), Int.ceil_intCast, neg_neg]

lemma schurT_eq_of_dyadic_decomp {a p : ℝ} (hp : ∃ j : ℤ, p = (2 : ℝ) ^ j)
    (hlo : p ≤ a) (hhi : a ≤ 2 * p) :
    schurT a = p ^ 2 + 3 * (a - p) ^ 2 := by
  rcases hp with ⟨j, rfl⟩
  have hp0 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le hp0 hlo
  unfold schurT
  rw [if_neg (not_le.mpr ha0)]
  by_cases heq : a = 2 * (2 : ℝ) ^ j
  · have h2j : 2 * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [heq, h2j, pDyadic_of_pow_two, ← h2j]; ring
  · have hlt : a < (2 : ℝ) ^ (j + 1) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact lt_of_le_of_ne (by linarith) (by intro h; exact heq (by linarith))
    rw [pDyadic_eq_zpow_of_interval hlo hlt]

/-- `schurT` is `3`-Lipschitz on `[0, 1]`. -/
lemma schurT_lipschitz {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |schurT x - schurT y| ≤ 3 * |x - y| := by
  -- Helper: schurT a ≤ 3 a^2 and for 0 ≤ a ≤ b ≤ 1, 0 ≤ schurT b - schurT a ≤ 3 (b - a)
  have hmono_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      0 ≤ schurT b - schurT a ∧ schurT b - schurT a ≤ 3 * (b - a) := by
    intro a b ha0 hab hb1
    -- For any t > 0 with t ≤ 1, schurT t ≤ t^2 (actually p^2 + 3(t-p)^2 ≤ t^2 since (t-p) ≤ p)
    -- Better: write schurT as piecewise quadratic on (2^j, 2^(j+1)] where derivative is 6(t - 2^j) ∈ [0, 3]!
    have hpiece : ∀ (u v : ℝ) (j : ℤ), j ≤ -1 → (2 : ℝ) ^ j ≤ u → u ≤ v → v ≤ (2 : ℝ) ^ (j + 1) →
        0 ≤ schurT v - schurT u ∧ schurT v - schurT u ≤ 3 * (v - u) := by
      intro u v j hj hu huv hv
      have h2p : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have hTu := schurT_eq_of_dyadic_decomp ⟨j, rfl⟩ hu (huv.trans (h2p ▸ hv))
      have hTv := schurT_eq_of_dyadic_decomp ⟨j, rfl⟩ (hu.trans huv) (h2p ▸ hv)
      rw [hTu, hTv]
      have hdiff : ((2 : ℝ) ^ j) ^ 2 + 3 * (v - (2 : ℝ) ^ j) ^ 2 -
          (((2 : ℝ) ^ j) ^ 2 + 3 * (u - (2 : ℝ) ^ j) ^ 2) =
          3 * (v - u) * ((v - (2 : ℝ) ^ j) + (u - (2 : ℝ) ^ j)) := by ring
      rw [hdiff]
      have h2j_le : (2 : ℝ) ^ j ≤ 1 / 2 := by
        have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
        norm_num at this; exact this
      have hsum_nn : 0 ≤ (v - (2 : ℝ) ^ j) + (u - (2 : ℝ) ^ j) := by linarith
      have hsum_le1 : (v - (2 : ℝ) ^ j) + (u - (2 : ℝ) ^ j) ≤ 1 := by linarith
      constructor
      · nlinarith
      · nlinarith
    -- Induction on the number of dyadic intervals between a and b when a > 0
    have hpos_case : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 →
        0 ≤ schurT b - schurT a ∧ schurT b - schurT a ≤ 3 * (b - a) := by
      intro a b ha0' hab' hb1'
      -- Let ja = -⌈log2(1/a)⌉, jb = -⌈log2(1/b)⌉
      -- Actually, simpler: induct on k = Int.toNat (jb - ja) where 2^j ≤ t ≤ 2^(j+1)!
      have hex_j : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ j : ℤ, j ≤ -1 ∧ (2 : ℝ) ^ j ≤ t ∧ t ≤ (2 : ℝ) ^ (j + 1) := by
        intro t ht0 ht1
        by_cases ht1eq : t = 1
        · subst ht1eq; refine ⟨-1, le_rfl, by norm_num, by norm_num⟩
        · have htlt : t < 1 := lt_of_le_of_ne ht1 ht1eq
          set c : ℤ := Int.ceil (Real.logb 2 (1 / t))
          have h1t : 1 < 1 / t := (one_lt_div ht0).mpr htlt
          have hlog_pos : 0 < Real.logb 2 (1 / t) := Real.logb_pos (by norm_num) h1t
          have hc_ge1 : 1 ≤ c := Int.ceil_pos.mpr hlog_pos
          have hbds := pDyadic_bounds ht0
          have hp_eq : pDyadic t = (2 : ℝ) ^ (-c) := by
            unfold pDyadic; rw [if_neg (not_le.mpr ht0)]
          rw [hp_eq] at hbds
          refine ⟨-c, by omega, hbds.2, ?_⟩
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; linarith
      obtain ⟨ja, hja_le, hja_lo, hja_hi⟩ := hex_j a ha0' (hab'.trans hb1')
      obtain ⟨jb, hjb_le, hjb_lo, hjb_hi⟩ := hex_j b (lt_of_lt_of_le ha0' hab') hb1'
      by_cases heq : a = b
      · subst heq; simp
      have hlt : a < b := lt_of_le_of_ne hab' heq
      have hjab' : ja ≤ jb := by
        by_contra hgt; push Not at hgt
        have h2 : (2 : ℝ) ^ (jb + 1) ≤ (2 : ℝ) ^ ja :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      -- Induct on d = (jb - ja).toNat
      have hind : ∀ (d : ℕ) (j : ℤ) (u v : ℝ), j + d ≤ -1 →
          (2 : ℝ) ^ j ≤ u → u ≤ v → v ≤ (2 : ℝ) ^ (j + d + 1) →
          0 ≤ schurT v - schurT u ∧ schurT v - schurT u ≤ 3 * (v - u) := by
        intro d
        induction d with
        | zero =>
          intro j u v hj hu huv hv
          simpa using hpiece u v j (by omega) hu huv (by simpa using hv)
        | succ d ih =>
          intro j u v hj hu huv hv
          by_cases hle : v ≤ (2 : ℝ) ^ (j + 1)
          · exact hpiece u v j (by omega) hu huv hle
          · push_neg at hle
            by_cases hu_ge : (2 : ℝ) ^ (j + 1) ≤ u
            · exact ih (j + 1) u v (by omega) hu_ge huv (by convert hv using 2; omega)
            · push_neg at hu_ge
              have h1 := hpiece u ((2 : ℝ) ^ (j + 1)) j (by omega) hu hu_ge.le le_rfl
              have h2 := ih (j + 1) ((2 : ℝ) ^ (j + 1)) v (by omega) le_rfl hle.le
                (by convert hv using 2; omega)
              exact ⟨by linarith, by linarith⟩
      have hd_eq : ja + ((jb - ja).toNat : ℤ) = jb := by omega
      exact hind (jb - ja).toNat ja a b (by omega) hja_lo hab' (by convert hjb_hi using 2; omega)
    by_cases ha0eq : a = 0
    · subst ha0eq
      by_cases hb0eq : b = 0
      · subst hb0eq; simp
      · have hbpos : 0 < b := lt_of_le_of_ne hab (Ne.symm hb0eq)
        have hT0 : schurT 0 = 0 := by unfold schurT; simp
        rw [hT0, sub_zero, sub_zero]
        unfold schurT
        rw [if_neg (not_le.mpr hbpos)]
        have hp := pDyadic_bounds hbpos
        have hp0 := pDyadic_pos hbpos
        constructor
        · positivity
        · -- p^2 + 3(b - p)^2 ≤ b^2 ≤ 3 b (since b ≤ 1 and p ≤ b ≤ 2p)
          have hle_b2 : (pDyadic b) ^ 2 + 3 * (b - pDyadic b) ^ 2 ≤ b ^ 2 := by
            nlinarith
          nlinarith
    · exact hpos_case a b (lt_of_le_of_ne ha0 (Ne.symm ha0eq)) hab hb1
  rcases le_total x y with hxy | hyx
  · have h := hmono_lip x y hx0 hxy hy1
    rw [abs_sub_comm, abs_of_nonneg h.1, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h.2
  · have h := hmono_lip y x hy0 hyx hx1
    rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith)]
    exact h.2

/-! #### Step 1: Indicator functions via coset toggle compression in `ℕ` with `Nat.xor` -/

/-- Number of ordered Schur triples `(x, y, x ⊕ y) ∈ A^3`. -/
def schurCount (A : Finset ℕ) : ℕ :=
  ((A ×ˢ A).filter fun p => (p.1 ^^^ p.2) ∈ A).card

lemma xor_lt_two_pow {d x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d) :
    x ^^^ y < 2 ^ d := Nat.xor_lt_two_pow hx hy

lemma testBit_log2_self {v : ℕ} (hv : v ≠ 0) : Nat.testBit v (Nat.log 2 v) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 hv
  have h2 : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
  have hdiv : v / 2 ^ Nat.log 2 v = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using h1
    · rw [pow_succ] at h2; omega
  simp [hdiv]

lemma testBit_eq_false_of_gt_log2 {v k : ℕ} (hv : v ≠ 0) (hk : Nat.log 2 v < k) :
    Nat.testBit v k = false := by
  apply Nat.testBit_lt_two_pow
  calc v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma lt_xor_of_testBit_false {u v : ℕ} (hv : v ≠ 0)
    (hu : Nat.testBit u (Nat.log 2 v) = false) :
    u < u ^^^ v := by
  -- Compare u and u ^^^ v by their highest differing bit, which is h = Nat.log 2 v!
  set h := Nat.log 2 v
  have hdiv_eq : u / 2 ^ (h + 1) = (u ^^^ v) / 2 ^ (h + 1) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor,
        testBit_eq_false_of_gt_log2 hv (by omega), Bool.xor_false]
  have hbit_u : (u % 2 ^ (h + 1)) / 2 ^ h = 0 := by
    have htb : Nat.testBit u h = false := hu
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    have hmod : (u % 2 ^ (h + 1)) / 2 ^ h = (u / 2 ^ h) % 2 := by
      rw [Nat.mod_pow_succ, Nat.add_mul_div_left _ _ (by positivity)]
      have : u % 2 ^ h < 2 ^ h := Nat.mod_lt _ (by positivity)
      rw [Nat.div_eq_of_lt this, zero_add]
    rw [hmod]
    simp only [decide_eq_false_iff_not] at htb
    omega
  have hbit_uv : ((u ^^^ v) % 2 ^ (h + 1)) / 2 ^ h = 1 := by
    have htb : Nat.testBit (u ^^^ v) h = true := by
      rw [Nat.testBit_xor, hu, testBit_log2_self hv]; rfl
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    have hmod : ((u ^^^ v) % 2 ^ (h + 1)) / 2 ^ h = ((u ^^^ v) / 2 ^ h) % 2 := by
      rw [Nat.mod_pow_succ, Nat.add_mul_div_left _ _ (by positivity)]
      have : (u ^^^ v) % 2 ^ h < 2 ^ h := Nat.mod_lt _ (by positivity)
      rw [Nat.div_eq_of_lt this, zero_add]
    rw [hmod]
    simp only [decide_eq_true_eq] at htb
    exact htb
  have hu_lt : u % 2 ^ (h + 1) < 2 ^ h := by
    have h1 := Nat.div_add_mod (u % 2 ^ (h + 1)) (2 ^ h)
    have hlt := Nat.mod_lt (u % 2 ^ (h + 1)) (by positivity : 0 < 2 ^ h)
    rw [hbit_u, mul_zero, zero_add] at h1
    omega
  have huv_ge : 2 ^ h ≤ (u ^^^ v) % 2 ^ (h + 1) := by
    have h1 := Nat.div_add_mod ((u ^^^ v) % 2 ^ (h + 1)) (2 ^ h)
    rw [hbit_uv, mul_one] at h1
    omega
  have hdu := Nat.div_add_mod u (2 ^ (h + 1))
  have hduv := Nat.div_add_mod (u ^^^ v) (2 ^ (h + 1))
  rw [hdiv_eq] at hdu
  omega

/-- Coset toggle compression `C_v(A)` along a nonzero vector `v`. -/
def compressSet (v : ℕ) (A : Finset ℕ) : Finset ℕ :=
  let h := Nat.log 2 v
  (A.filter fun x => Nat.testBit x h = false) ∪
  ((A.filter fun x => Nat.testBit x h = true).image fun x =>
    if (x ^^^ v) ∈ A then x else x ^^^ v)

lemma mem_compressSet_iff {v : ℕ} (hv : v ≠ 0) (A : Finset ℕ) (x : ℕ) :
    x ∈ compressSet v A ↔
      if Nat.testBit x (Nat.log 2 v) = false then
        x ∈ A ∨ (x ^^^ v) ∈ A
      else
        x ∈ A ∧ (x ^^^ v) ∈ A := by
  set h := Nat.log 2 v
  have hvh : Nat.testBit v h = true := testBit_log2_self hv
  have hbit_flip : ∀ y, Nat.testBit (y ^^^ v) h = !Nat.testBit y h := by
    intro y; rw [Nat.testBit_xor, hvh]; cases Nat.testBit y h <;> rfl
  unfold compressSet
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  split_ifs with hx
  · constructor
    · rintro (⟨hA, _⟩ | ⟨y, ⟨hyA, hyh⟩, hyx⟩)
      · exact Or.inl hA
      · split_ifs at hyx with hyvv
        · exfalso; rw [← hyx] at hx; dsimp only [h] at hx; rw [hyh] at hx; cases hx
        · right; rw [← hyx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; exact hyA
    · rintro (hA | hxvA)
      · left; exact ⟨hA, hx⟩
      · by_cases hxA : x ∈ A
        · left; exact ⟨hxA, hx⟩
        · right
          refine ⟨x ^^^ v, ⟨hxvA, by rw [hbit_flip, hx]; rfl⟩, ?_⟩
          have heq : (x ^^^ v) ^^^ v = x := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          simp [heq, hxA]
  · have hx1 : Nat.testBit x h = true := by cases h' : Nat.testBit x h <;> simp_all
    constructor
    · rintro (⟨_, hfalse⟩ | ⟨y, ⟨hyA, hyh⟩, hyx⟩)
      · dsimp only [h] at hx1; rw [hx1] at hfalse; cases hfalse
      · split_ifs at hyx with hyvv
        · subst hyx; exact ⟨hyA, hyvv⟩
        · exfalso; rw [← hyx, hbit_flip, hyh] at hx1; simp at hx1
    · rintro ⟨hxA, hxvA⟩
      right
      refine ⟨x, ⟨hxA, hx1⟩, ?_⟩
      simp [hxvA]

lemma compressSet_lt {d v : ℕ} (hv : v ≠ 0) (hvd : v < 2 ^ d) (A : Finset ℕ)
    (hA : ∀ x ∈ A, x < 2 ^ d) : ∀ x ∈ compressSet v A, x < 2 ^ d := by
  intro x hx
  rw [mem_compressSet_iff hv] at hx
  split_ifs at hx
  · rcases hx with hxA | hxvA
    · exact hA x hxA
    · have : x = (x ^^^ v) ^^^ v := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [this]; exact xor_lt_two_pow (hA _ hxvA) hvd
  · exact hA x hx.1

lemma compressSet_card {d v : ℕ} (hv : v ≠ 0) (hvd : v < 2 ^ d) (A : Finset ℕ)
    (hA : ∀ x ∈ A, x < 2 ^ d) : (compressSet v A).card = A.card := by
  set h := Nat.log 2 v
  set U := (Finset.range (2 ^ d)).filter fun u => Nat.testBit u h = false
  have hvh : Nat.testBit v h = true := testBit_log2_self hv
  have hbit_flip : ∀ y, Nat.testBit (y ^^^ v) h = !Nat.testBit y h := by
    intro y; rw [Nat.testBit_xor, hvh]; cases Nat.testBit y h <;> rfl
  -- Count elements of any subset B ⊆ range(2^d) by pairing u ∈ U with u ^^^ v
  have hcount : ∀ B : Finset ℕ, (∀ x ∈ B, x < 2 ^ d) →
      B.card = ∑ u ∈ U, ((if u ∈ B then 1 else 0) + (if (u ^^^ v) ∈ B then 1 else 0)) := by
    intro B hB
    have hsplit : B = (B.filter fun x => Nat.testBit x h = false) ∪
        (B.filter fun x => Nat.testBit x h = true) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      cases Nat.testBit x h <;> simp
    have hdisj : Disjoint (B.filter fun x => Nat.testBit x h = false)
        (B.filter fun x => Nat.testBit x h = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
    have hcard_split : B.card = (B.filter fun x => Nat.testBit x h = false).card +
        (B.filter fun x => Nat.testBit x h = true).card := by
      conv_lhs => rw [hsplit]
      exact Finset.card_union_of_disjoint hdisj
    rw [hcard_split, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.card_filter]
      congr 1; ext x; simp only [U, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hxB, hxf⟩ => ⟨⟨hB x hxB, hxf⟩, hxB⟩, fun ⟨⟨_, hxf⟩, hxB⟩ => ⟨hxB, hxf⟩⟩
    · rw [← Finset.card_filter]
      apply Finset.card_bij (fun x _ => x ^^^ v)
      · intro x hx
        simp only [Finset.mem_filter] at hx
        simp only [U, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨xor_lt_two_pow (hB x hx.1) hvd, by rw [hbit_flip, hx.2]; rfl⟩, ?_⟩
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; exact hx.1
      · intro x1 _ x2 _ heq
        have := congrArg (· ^^^ v) heq
        simpa [Nat.xor_assoc] using this
      · intro u hu
        simp only [U, Finset.mem_filter, Finset.mem_range] at hu
        refine ⟨u ^^^ v, Finset.mem_filter.mpr ⟨hu.2, by rw [hbit_flip, hu.1.2]; rfl⟩, ?_⟩
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hcount (compressSet v A) (compressSet_lt hv hvd A hA), hcount A hA]
  apply Finset.sum_congr rfl
  intro u hu
  have huf : Nat.testBit u (Nat.log 2 v) = false := (Finset.mem_filter.mp hu).2
  have huvt : Nat.testBit (u ^^^ v) (Nat.log 2 v) = true := by
    change Nat.testBit (u ^^^ v) h = true; rw [hbit_flip]; exact congrArg (!·) huf
  have huvv : (u ^^^ v) ^^^ v = u := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  simp only [mem_compressSet_iff hv, huf, ↓reduceIte, huvt, Bool.true_eq_false, huvv]
  by_cases h1 : u ∈ A <;> by_cases h2 : (u ^^^ v) ∈ A <;> simp [h1, h2]

/-- Coset toggle compression never decreases `schurCount`. -/
lemma schurCount_le_compressSet {d v : ℕ} (hv : v ≠ 0) (hvd : v < 2 ^ d) (A : Finset ℕ)
    (hA : ∀ x ∈ A, x < 2 ^ d) : schurCount A ≤ schurCount (compressSet v A) := by
  set h := Nat.log 2 v
  set U := (Finset.range (2 ^ d)).filter fun u => Nat.testBit u h = false
  have hvh : Nat.testBit v h = true := testBit_log2_self hv
  have hbit_flip : ∀ y, Nat.testBit (y ^^^ v) h = !Nat.testBit y h := by
    intro y; rw [Nat.testBit_xor, hvh]; cases Nat.testBit y h <;> rfl
  -- Decompose schurCount B as ∑ (u1, u2) ∈ U × U, fiberCount B u1 u2
  let fiberCount (B : Finset ℕ) (u1 u2 : ℕ) : ℕ :=
    (if u1 ∈ B ∧ u2 ∈ B ∧ (u1 ^^^ u2) ∈ B then 1 else 0) +
    (if u1 ∈ B ∧ (u2 ^^^ v) ∈ B ∧ ((u1 ^^^ u2) ^^^ v) ∈ B then 1 else 0) +
    (if (u1 ^^^ v) ∈ B ∧ u2 ∈ B ∧ ((u1 ^^^ u2) ^^^ v) ∈ B then 1 else 0) +
    (if (u1 ^^^ v) ∈ B ∧ (u2 ^^^ v) ∈ B ∧ (u1 ^^^ u2) ∈ B then 1 else 0)
  have hdecomp : ∀ B : Finset ℕ, (∀ x ∈ B, x < 2 ^ d) →
      schurCount B = ∑ p ∈ U ×ˢ U, fiberCount B p.1 p.2 := by
    intro B hB
    -- Bijection between (B × B).filter(p.1 ^^^ p.2 ∈ B) and ∑_{(u1,u2) ∈ U×U} fiber
    let toBase (x : ℕ) : ℕ := if Nat.testBit x h = false then x else x ^^^ v
    have htoBase_mem : ∀ x < 2 ^ d, toBase x ∈ U := by
      intro x hx
      simp only [U, Finset.mem_filter, Finset.mem_range, toBase]
      split_ifs with hxf
      · exact ⟨hx, hxf⟩
      · have hxt : Nat.testBit x h = true := by cases h' : Nat.testBit x h <;> simp_all
        exact ⟨xor_lt_two_pow hx hvd, by rw [hbit_flip, hxt]; rfl⟩
    unfold schurCount
    rw [Finset.card_eq_sum_ones]
    have hmap : ∑ p ∈ (B ×ˢ B).filter (fun p => (p.1 ^^^ p.2) ∈ B), 1 =
        ∑ q ∈ U ×ˢ U, ∑ p ∈ ((B ×ˢ B).filter (fun p => (p.1 ^^^ p.2) ∈ B)).filter
          (fun p => (toBase p.1, toBase p.2) = q), 1 := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (toBase p.1, toBase p.2))
        (fun p hp => by
          have hp1 : p.1 ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          have hp2 : p.2 ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          exact Finset.mem_product.mpr ⟨htoBase_mem p.1 (hB _ hp1), htoBase_mem p.2 (hB _ hp2)⟩) _
    rw [hmap]
    apply Finset.sum_congr rfl
    rintro ⟨q1, q2⟩ hq
    have hq1 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
    have hq2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
    have hfib : (((B ×ˢ B).filter (fun p => (p.1 ^^^ p.2) ∈ B)).filter
        (fun p => (toBase p.1, toBase p.2) = (q1, q2))).card = fiberCount B q1 q2 := by
      have hsub : (((B ×ˢ B).filter (fun p => (p.1 ^^^ p.2) ∈ B)).filter
          (fun p => (toBase p.1, toBase p.2) = (q1, q2))) =
          ({(q1, q2), (q1, q2 ^^^ v), (q1 ^^^ v, q2), (q1 ^^^ v, q2 ^^^ v)} : Finset (ℕ × ℕ)).filter
            (fun p => p.1 ∈ B ∧ p.2 ∈ B ∧ (p.1 ^^^ p.2) ∈ B) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hxB, hyB⟩, hxyB⟩, hxbase, hybase⟩
          refine ⟨?_, hxB, hyB, hxyB⟩
          simp only [toBase] at hxbase hybase
          split_ifs at hxbase hybase
          · left; exact ⟨hxbase, hybase⟩
          · right; left; exact ⟨hxbase, by rw [← hybase, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
          · right; right; left; exact ⟨by rw [← hxbase, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero], hybase⟩
          · right; right; right
            exact ⟨by rw [← hxbase, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero],
                   by rw [← hybase, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
        · rintro ⟨hmem, hxB, hyB, hxyB⟩
          refine ⟨⟨⟨hxB, hyB⟩, hxyB⟩, ?_⟩
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [toBase, hq1, hq2]
          · simp [toBase, hq1, hbit_flip, hq2, Nat.xor_assoc]
          · simp [toBase, hq2, hbit_flip, hq1, Nat.xor_assoc]
          · simp [toBase, hbit_flip, hq1, hq2, Nat.xor_assoc]
      rw [hsub]
      have hne1 : q1 ≠ q1 ^^^ v := by
        intro heq; have := congrArg (fun z => Nat.testBit z h) heq; rw [hbit_flip, hq1] at this; simp at this
      have hne2 : q2 ≠ q2 ^^^ v := by
        intro heq; have := congrArg (fun z => Nat.testBit z h) heq; rw [hbit_flip, hq2] at this; simp at this
      have hx1 : q1 ^^^ (q2 ^^^ v) = (q1 ^^^ q2) ^^^ v := (Nat.xor_assoc _ _ _).symm
      have hx2 : (q1 ^^^ v) ^^^ q2 = (q1 ^^^ q2) ^^^ v := by
        rw [Nat.xor_comm (q1 ^^^ v) q2, ← Nat.xor_assoc, Nat.xor_comm q2 q1]
      have hx3 : (q1 ^^^ v) ^^^ (q2 ^^^ v) = q1 ^^^ q2 := by
        calc (q1 ^^^ v) ^^^ (q2 ^^^ v) = (q1 ^^^ q2) ^^^ (v ^^^ v) := by
              rw [Nat.xor_assoc, Nat.xor_comm v (q2 ^^^ v), Nat.xor_assoc, Nat.xor_comm v v,
                  ← Nat.xor_assoc]
          _ = q1 ^^^ q2 := by rw [Nat.xor_self, Nat.xor_zero]
      simp only [Finset.filter_insert, Finset.filter_singleton, fiberCount, hx1, hx2, hx3]
      split_ifs <;> simp [Finset.card_insert_of_notMem, hne1, hne2]
    rw [← Finset.card_eq_sum_ones, hfib]
  rw [hdecomp A hA, hdecomp (compressSet v A) (compressSet_lt hv hvd A hA)]
  apply Finset.sum_le_sum
  intro ⟨u1, u2⟩ hq
  have hu1f : Nat.testBit u1 (Nat.log 2 v) = false := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
  have hu2f : Nat.testBit u2 (Nat.log 2 v) = false := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
  have hu3f : Nat.testBit (u1 ^^^ u2) (Nat.log 2 v) = false := by rw [Nat.testBit_xor, hu1f, hu2f]; rfl
  have h1t : Nat.testBit (u1 ^^^ v) (Nat.log 2 v) = true := by
    change Nat.testBit (u1 ^^^ v) h = true; rw [hbit_flip]; exact congrArg (!·) hu1f
  have h2t : Nat.testBit (u2 ^^^ v) (Nat.log 2 v) = true := by
    change Nat.testBit (u2 ^^^ v) h = true; rw [hbit_flip]; exact congrArg (!·) hu2f
  have h3t : Nat.testBit ((u1 ^^^ u2) ^^^ v) (Nat.log 2 v) = true := by
    change Nat.testBit ((u1 ^^^ u2) ^^^ v) h = true; rw [hbit_flip]; exact congrArg (!·) hu3f
  have h1v : (u1 ^^^ v) ^^^ v = u1 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have h2v : (u2 ^^^ v) ^^^ v = u2 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have h3v : ((u1 ^^^ u2) ^^^ v) ^^^ v = u1 ^^^ u2 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  simp only [fiberCount, mem_compressSet_iff hv, hu1f, hu2f, hu3f, h1t, h2t, h3t,
    h1v, h2v, h3v, ↓reduceIte, Bool.true_eq_false]
  by_cases a1 : u1 ∈ A <;> by_cases b1 : (u1 ^^^ v) ∈ A <;>
    by_cases a2 : u2 ∈ A <;> by_cases b2 : (u2 ^^^ v) ∈ A <;>
    by_cases a3 : (u1 ^^^ u2) ∈ A <;> by_cases b3 : ((u1 ^^^ u2) ^^^ v) ∈ A <;>
    simp [a1, b1, a2, b2, a3, b3]

/-- Coset toggle compression strictly decreases `∑ x ∈ A, x` when `v = a ^^^ b` with `b < a`, `a ∈ A`, `b ∉ A`. -/
lemma sum_compressSet_lt {d a b : ℕ} (ha : a < 2 ^ d) (hba : b < a)
    (A : Finset ℕ) (hA : ∀ x ∈ A, x < 2 ^ d) (haA : a ∈ A) (hbA : b ∉ A) :
    ∑ x ∈ compressSet (a ^^^ b) A, x < ∑ x ∈ A, x := by
  set v := a ^^^ b
  have hv : v ≠ 0 := by
    intro h0; apply ne_of_gt hba
    apply Nat.eq_of_testBit_eq; intro k
    have := congrArg (fun x => Nat.testBit x k) h0
    simp only [v, Nat.testBit_xor, Nat.zero_testBit] at this
    cases h1 : Nat.testBit a k <;> cases h2 : Nat.testBit b k <;> simp_all
  have hvd : v < 2 ^ d := xor_lt_two_pow ha (lt_trans hba ha)
  set h := Nat.log 2 v
  set U := (Finset.range (2 ^ d)).filter fun u => Nat.testBit u h = false
  have hvh : Nat.testBit v h = true := testBit_log2_self hv
  have hbit_flip : ∀ y, Nat.testBit (y ^^^ v) h = !Nat.testBit y h := by
    intro y; rw [Nat.testBit_xor, hvh]; cases Nat.testBit y h <;> rfl
  -- Show b ∈ U (since b < a = b ^^^ v, bit h of b must be false!)
  have hbh : Nat.testBit b h = false := by
    by_contra hbt
    have hbt' : Nat.testBit b h = true := by cases h' : Nat.testBit b h <;> simp_all
    have hah : Nat.testBit a h = false := by
      have : a = b ^^^ v := by simp only [v]; rw [Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [this, hbit_flip, hbt']; rfl
    have hab : a < a ^^^ v := lt_xor_of_testBit_false hv hah
    have hav : a ^^^ v = b := by simp only [v]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hav] at hab; omega
  have hbU : b ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hba ha), hbh⟩
  -- Express ∑ x ∈ B, x = ∑ u ∈ U, ((if u ∈ B then u else 0) + (if u ^^^ v ∈ B then u ^^^ v else 0))
  have hsum_eq : ∀ B : Finset ℕ, (∀ x ∈ B, x < 2 ^ d) →
      ∑ x ∈ B, x = ∑ u ∈ U, ((if u ∈ B then u else 0) + (if (u ^^^ v) ∈ B then u ^^^ v else 0)) := by
    intro B hB
    have hsplit : B = (B.filter fun x => Nat.testBit x h = false) ∪
        (B.filter fun x => Nat.testBit x h = true) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases Nat.testBit x h <;> simp
    have hdisj : Disjoint (B.filter fun x => Nat.testBit x h = false)
        (B.filter fun x => Nat.testBit x h = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
    have hsum_split : ∑ x ∈ B, x = (∑ x ∈ B.filter (fun x => Nat.testBit x h = false), x) +
        (∑ x ∈ B.filter (fun x => Nat.testBit x h = true), x) := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    rw [hsum_split, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter]
      congr 1; ext x; simp only [U, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hxB, hxf⟩ => ⟨⟨hB x hxB, hxf⟩, hxB⟩, fun ⟨⟨_, hxf⟩, hxB⟩ => ⟨hxB, hxf⟩⟩
    · rw [← Finset.sum_filter]
      apply Finset.sum_bij (fun x _ => x ^^^ v)
      · intro x hx
        simp only [Finset.mem_filter] at hx
        simp only [U, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨xor_lt_two_pow (hB x hx.1) hvd, by rw [hbit_flip, hx.2]; rfl⟩, ?_⟩
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; exact hx.1
      · intro x1 _ x2 _ heq
        have := congrArg (· ^^^ v) heq; simpa [Nat.xor_assoc] using this
      · intro u hu
        simp only [U, Finset.mem_filter, Finset.mem_range] at hu
        refine ⟨u ^^^ v, Finset.mem_filter.mpr ⟨hu.2, by rw [hbit_flip, hu.1.2]; rfl⟩, ?_⟩
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · intro x _; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hsum_eq (compressSet v A) (compressSet_lt hv hvd A hA), hsum_eq A hA]
  apply Finset.sum_lt_sum
  · intro u hu
    have huf : Nat.testBit u (Nat.log 2 v) = false := (Finset.mem_filter.mp hu).2
    have huvt : Nat.testBit (u ^^^ v) (Nat.log 2 v) = true := by
      change Nat.testBit (u ^^^ v) h = true; rw [hbit_flip]; exact congrArg (!·) huf
    have huvv : (u ^^^ v) ^^^ v = u := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hlt := lt_xor_of_testBit_false hv huf
    simp only [mem_compressSet_iff hv, huf, ↓reduceIte, huvt, Bool.true_eq_false, huvv]
    by_cases h1 : u ∈ A <;> by_cases h2 : (u ^^^ v) ∈ A <;> simp [h1, h2] <;> omega
  · refine ⟨b, hbU, ?_⟩
    have hbv : b ^^^ v = a := by
      simp only [v]; rw [Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hbh' : Nat.testBit b (Nat.log 2 v) = false := hbh
    have hbt : Nat.testBit a (Nat.log 2 v) = true := by
      rw [← hbv]; change Nat.testBit (b ^^^ v) h = true; rw [hbit_flip, hbh]; rfl
    have hav : a ^^^ v = b := by simp only [v]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    simp only [hbv, mem_compressSet_iff hv, hbh', ↓reduceIte, hbt, Bool.true_eq_false, hav, hbA, haA]
    simpa using hba

/-- **Step 1 of Proposition 2**: Every `A ⊆ {0, ..., 2^d - 1}` of size `m` has
    `schurCount A ≤ schurCount (range m)`. -/
theorem schurCount_le_range {d : ℕ} (A : Finset ℕ) (hA : ∀ x ∈ A, x < 2 ^ d) :
    schurCount A ≤ schurCount (Finset.range A.card) := by
  -- Strong induction on ∑ x ∈ A, x
  suffices h : ∀ (S : ℕ) (A : Finset ℕ), (∀ x ∈ A, x < 2 ^ d) → ∑ x ∈ A, x = S →
      schurCount A ≤ schurCount (Finset.range A.card) from h _ A hA rfl
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro A hA hsum
    by_cases heq : A = Finset.range A.card
    · conv_lhs => rw [heq]
    · -- Since A ≠ range A.card and both have the same cardinality, ∃ b < A.card with b ∉ A
      -- and ∃ a ∈ A with a ≥ A.card (so b < a)
      have hb_ex : ∃ b ∈ Finset.range A.card, b ∉ A := by
        by_contra hall; push_neg at hall
        have hsub : Finset.range A.card ⊆ A := hall
        have := Finset.eq_of_subset_of_card_le hsub (by simp)
        exact heq this.symm
      have ha_ex : ∃ a ∈ A, a ∉ Finset.range A.card := by
        by_contra hall; push_neg at hall
        have hsub : A ⊆ Finset.range A.card := hall
        have := Finset.eq_of_subset_of_card_le hsub (by simp)
        exact heq this
      rcases hb_ex with ⟨b, hb_rng, hbA⟩
      rcases ha_ex with ⟨a, haA, ha_rng⟩
      have hb_lt : b < A.card := Finset.mem_range.mp hb_rng
      have ha_ge : A.card ≤ a := by simpa [Finset.mem_range] using ha_rng
      have hba : b < a := lt_of_lt_of_le hb_lt ha_ge
      set v := a ^^^ b
      have hv : v ≠ 0 := by
        intro h0; apply ne_of_gt hba
        apply Nat.eq_of_testBit_eq; intro k
        have := congrArg (fun x => Nat.testBit x k) h0
        simp only [v, Nat.testBit_xor, Nat.zero_testBit] at this
        cases h1 : Nat.testBit a k <;> cases h2 : Nat.testBit b k <;> simp_all
      have hvd : v < 2 ^ d := xor_lt_two_pow (hA a haA) (lt_trans hba (hA a haA))
      have hlt_sum : ∑ x ∈ compressSet v A, x < S := by
        rw [← hsum]; exact sum_compressSet_lt (hA a haA) hba A hA haA hbA
      have hle1 := schurCount_le_compressSet hv hvd A hA
      have hcard := compressSet_card hv hvd A hA
      have hle2 := ih (∑ x ∈ compressSet v A, x) hlt_sum (compressSet v A)
        (compressSet_lt hv hvd A hA) rfl
      rw [hcard] at hle2
      exact hle1.trans hle2

/-- Exact formula for `schurCount (range m)`: for `m = 2^j + r` (`0 ≤ r < 2^j`),
    `schurCount (range m) = (2^j)^2 + 3 r^2`. -/
theorem schurCount_range_eq (m : ℕ) (hm : 0 < m) :
    let q := 2 ^ Nat.log 2 m
    let r := m - q
    schurCount (Finset.range m) = q ^ 2 + 3 * r ^ 2 := by
  intro q r
  set j := Nat.log 2 m
  have hq_le : q ≤ m := Nat.pow_log_le_self 2 hm.ne'
  have hm_lt : m < 2 * q := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    rw [pow_succ'] at this; exact this
  have hr_lt : r < q := by omega
  -- Helper: for x < q = 2^j, x + q = x ^^^ q
  have hadd_xor : ∀ x < q, x + q = x ^^^ q := by
    intro x hx
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor]
    by_cases hkj : k < j
    · have hqk : Nat.testBit q k = false := by
        simp only [q, Nat.testBit_two_pow]; exact decide_eq_false (Nat.ne_of_gt hkj)
      rw [hqk, Bool.xor_false]
      have hdiv : (x + q) / 2 ^ k = x / 2 ^ k + 2 ^ (j - k) := by
        have hqeq : q = 2 ^ k * 2 ^ (j - k) := by
          change 2 ^ j = 2 ^ k * 2 ^ (j - k)
          rw [← pow_add, Nat.add_sub_cancel' hkj.le]
        rw [hqeq, Nat.add_mul_div_left _ _ (by positivity)]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
      have h2even : 2 ^ (j - k) % 2 = 0 := by
        have hpos : 1 ≤ j - k := by omega
        have : 2 ^ (j - k) = 2 * 2 ^ (j - k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        omega
      congr 1; rw [Nat.add_mod, h2even, add_zero, Nat.mod_mod]
    · by_cases hkeq : k = j
      · rw [hkeq]
        have hqk : Nat.testBit q j = true := by simp [q, j, Nat.testBit_two_pow]
        have hxk : Nat.testBit x j = false := Nat.testBit_lt_two_pow hx
        rw [hqk, hxk, Bool.false_xor, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (x + q) / 2 ^ j = 1 := by
          have h1 : (x + 2 ^ j) / 2 ^ j = x / 2 ^ j + 1 := Nat.add_div_right x (by positivity)
          have h0 : x / 2 ^ j = 0 := Nat.div_eq_of_lt hx
          change (x + 2 ^ j) / 2 ^ j = 1; omega
        simp [hdiv]
      · have hkgt : j < k := by omega
        have hlt : x + q < 2 ^ k := by
          have h2 : 2 * q ≤ 2 ^ k := by
            have : 2 * q = 2 ^ (j + 1) := by change 2 * 2 ^ j = 2 ^ (j + 1); rw [pow_succ']
            rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rw [Nat.testBit_lt_two_pow hlt,
            Nat.testBit_lt_two_pow (lt_trans hx (Nat.pow_lt_pow_right (by norm_num) hkgt)),
            Nat.testBit_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) hkgt)]
        rfl
  -- Partition (range m × range m).filter(p.1 ^^^ p.2 < m) into 4 quadrants: (<q, <q), (<q, ≥q), (≥q, <q), (≥q, ≥q)
  set P := (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 ^^^ p.2 < m
  have hP_eq : schurCount (Finset.range m) = P.card := by
    unfold schurCount; simp [P]
  rw [hP_eq]
  set P00 := P.filter fun p => p.1 < q ∧ p.2 < q
  set P01 := P.filter fun p => p.1 < q ∧ q ≤ p.2
  set P10 := P.filter fun p => q ≤ p.1 ∧ p.2 < q
  set P11 := P.filter fun p => q ≤ p.1 ∧ q ≤ p.2
  have hpart : P.card = P00.card + P01.card + P10.card + P11.card := by
    have h1 : P = (P00 ∪ P01) ∪ (P10 ∪ P11) := by
      ext p; simp only [P00, P01, P10, P11, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h1 : p.1 < q <;> by_cases h2 : p.2 < q
        · left; left; exact ⟨hp, h1, h2⟩
        · left; right; exact ⟨hp, h1, by omega⟩
        · right; left; exact ⟨hp, by omega, h2⟩
        · right; right; exact ⟨hp, by omega, by omega⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp
    have hd1 : Disjoint P00 P01 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd2 : Disjoint P10 P11 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd3 : Disjoint (P00 ∪ P01) (P10 ∪ P11) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P00, P01, P10, P11, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      omega
    rw [h1, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2]
    ring
  rw [hpart]
  -- P00 = range q × range q (card = q^2)
  have h00 : P00.card = q ^ 2 := by
    have heq : P00 = Finset.range q ×ˢ Finset.range q := by
      ext ⟨x, y⟩
      simp only [P00, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨_, hx, hy⟩; exact ⟨hx, hy⟩
      · rintro ⟨hx, hy⟩
        exact ⟨⟨⟨lt_of_lt_of_le hx hq_le, lt_of_lt_of_le hy hq_le⟩,
          lt_of_lt_of_le (xor_lt_two_pow hx hy) hq_le⟩, hx, hy⟩
    rw [heq, Finset.card_product, Finset.card_range, sq]
  -- P11 ≃ range r × range r (card = r^2)
  have h11 : P11.card = r ^ 2 := by
    rw [sq, ← Finset.card_range r, ← Finset.card_product]
    apply Finset.card_bij (fun p _ => (p.1 - q, p.2 - q))
    · intro p hp
      simp only [P11, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_product, Finset.mem_range]; omega
    · intro p1 hp1 p2 hp2 heq
      simp only [P11, Finset.mem_filter] at hp1 hp2
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      refine ⟨(a + q, b + q), ?_, by simp⟩
      simp only [P11, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have haq : a < q := lt_trans hab.1 hr_lt
      have hbq : b < q := lt_trans hab.2 hr_lt
      have hxor : (a + q) ^^^ (b + q) = a ^^^ b := by
        rw [hadd_xor a haq, hadd_xor b hbq]
        calc (a ^^^ q) ^^^ (b ^^^ q) = (a ^^^ b) ^^^ (q ^^^ q) := by
              rw [Nat.xor_assoc, Nat.xor_comm q (b ^^^ q), Nat.xor_assoc, Nat.xor_comm q q,
                  ← Nat.xor_assoc]
          _ = a ^^^ b := by rw [Nat.xor_self, Nat.xor_zero]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega, by omega⟩
      rw [hxor]
      exact lt_of_lt_of_le (xor_lt_two_pow haq hbq) hq_le
  -- P01 ≃ range r × range r via (x, y) ↦ (y - q, (x ^^^ y) - q) (card = r^2)
  have h01 : P01.card = r ^ 2 := by
    rw [sq, ← Finset.card_range r, ← Finset.card_product]
    apply Finset.card_bij (fun p _ => (p.2 - q, (p.1 ^^^ p.2) - q))
    · intro p hp
      simp only [P01, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_product, Finset.mem_range]
      have h2q : p.2 - q < q := by omega
      have h2eq : p.2 = (p.2 - q) + q := by omega
      have hxor : p.1 ^^^ p.2 = (p.1 ^^^ (p.2 - q)) + q := by
        conv_lhs => rw [h2eq]
        rw [hadd_xor (p.2 - q) h2q, ← Nat.xor_assoc, ← hadd_xor _ (xor_lt_two_pow hp.2.1 h2q)]
      have h12 : p.1 ^^^ p.2 < m := hp.1.2
      omega
    · intro p1 hp1 p2 hp2 heq
      simp only [P01, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
      simp only [Prod.mk.injEq] at heq
      have hp2eq : p1.2 = p2.2 := by omega
      have h2q1 : p1.2 - q < q := by omega
      have h2q2 : p2.2 - q < q := by omega
      have hxor1 : p1.1 ^^^ p1.2 = (p1.1 ^^^ (p1.2 - q)) + q := by
        have he1 : p1.2 = (p1.2 - q) + q := by omega
        conv_lhs => rw [he1]
        rw [hadd_xor _ h2q1, ← Nat.xor_assoc, ← hadd_xor _ (xor_lt_two_pow hp1.2.1 h2q1)]
      have hxor2 : p2.1 ^^^ p2.2 = (p2.1 ^^^ (p2.2 - q)) + q := by
        have he2 : p2.2 = (p2.2 - q) + q := by omega
        conv_lhs => rw [he2]
        rw [hadd_xor _ h2q2, ← Nat.xor_assoc, ← hadd_xor _ (xor_lt_two_pow hp2.2.1 h2q2)]
      have hxe : p1.1 ^^^ p1.2 = p2.1 ^^^ p2.2 := by omega
      rw [hp2eq] at hxe
      have hp1eq : p1.1 = p2.1 := by
        have := congrArg (· ^^^ p2.2) hxe; simpa [Nat.xor_assoc] using this
      exact Prod.ext hp1eq hp2eq
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      have haq : a < q := lt_trans hab.1 hr_lt
      have hbq : b < q := lt_trans hab.2 hr_lt
      refine ⟨(a ^^^ b, a + q), ?_, ?_⟩
      · simp only [P01, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        have hxor : (a ^^^ b) ^^^ (a + q) = b + q := by
          rw [hadd_xor a haq, ← Nat.xor_assoc, Nat.xor_comm (a ^^^ b) a, ← Nat.xor_assoc,
              Nat.xor_self, Nat.zero_xor, ← hadd_xor b hbq]
        have habq : a ^^^ b < q := xor_lt_two_pow haq hbq
        exact ⟨⟨⟨lt_of_lt_of_le habq hq_le, by omega⟩, by omega⟩, habq, by omega⟩
      · have hxor : (a ^^^ b) ^^^ (a + q) = b + q := by
          rw [hadd_xor a haq, ← Nat.xor_assoc, Nat.xor_comm (a ^^^ b) a, ← Nat.xor_assoc,
              Nat.xor_self, Nat.zero_xor, ← hadd_xor b hbq]
        simp [hxor]
  -- P10 ≃ P01 by swapping coordinates (card = r^2)
  have h10 : P10.card = P01.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P10, P01, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      rw [Nat.xor_comm]; exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2⟩, hp.2.2, hp.2.1⟩
    · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro p hp
      simp only [P01, P10, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      refine ⟨(p.2, p.1), ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [Nat.xor_comm]; exact hp.1.2⟩, hp.2.2, hp.2.1⟩, rfl⟩
  rw [h00, h11, h10, h01]; ring

/-- Combining Step 1: for any `A ⊆ {0, ..., 2^d - 1}`, `schurCount A / (2^d)^2 ≤ T(|A| / 2^d)`. -/
theorem schurCount_div_le_schurT {d : ℕ} (A : Finset ℕ) (hA : ∀ x ∈ A, x < 2 ^ d) :
    (schurCount A : ℝ) / ((2 : ℝ) ^ d) ^ 2 ≤ schurT ((A.card : ℝ) / (2 : ℝ) ^ d) := by
  by_cases h0 : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp h0
    subst hAe
    simp [schurCount, schurT]
  · have hm : 0 < A.card := Nat.pos_of_ne_zero h0
    have hle : (schurCount A : ℝ) ≤ (schurCount (Finset.range A.card) : ℝ) :=
      Nat.cast_le.mpr (schurCount_le_range A hA)
    rw [schurCount_range_eq A.card hm] at hle
    set q := 2 ^ Nat.log 2 A.card
    set r := A.card - q
    have hq_le : q ≤ A.card := Nat.pow_log_le_self 2 hm.ne'
    have hm_lt : A.card < 2 * q := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) A.card
      rw [pow_succ'] at this; exact this
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    set p : ℝ := (q : ℝ) / (2 : ℝ) ^ d
    have hp_zpow : ∃ j : ℤ, p = (2 : ℝ) ^ j := by
      refine ⟨(Nat.log 2 A.card : ℤ) - (d : ℤ), ?_⟩
      simp only [p, q, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hlo : p ≤ (A.card : ℝ) / (2 : ℝ) ^ d := by
      simp only [p]; gcongr
    have hhi : (A.card : ℝ) / (2 : ℝ) ^ d ≤ 2 * p := by
      simp only [p]; rw [← mul_div_assoc]; gcongr; exact_mod_cast hm_lt.le
    rw [schurT_eq_of_dyadic_decomp hp_zpow hlo hhi]
    have hr_cast : (r : ℝ) = (A.card : ℝ) - (q : ℝ) := Nat.cast_sub hq_le
    have hident : (((q ^ 2 + 3 * r ^ 2 : ℕ) : ℝ)) / ((2 : ℝ) ^ d) ^ 2 =
        p ^ 2 + 3 * ((A.card : ℝ) / (2 : ℝ) ^ d - p) ^ 2 := by
      push_cast; rw [hr_cast]; simp only [p]; field_simp [h2d.ne']
    rw [← hident]
    exact div_le_div_of_nonneg_right hle (sq_nonneg _)

/-! #### Step 2: Lifting to `[0, 1]`-valued functions (Proposition 2) -/

/-- **Proposition 2 (Optimality of `T(a)` Within Conditioned Linear Hashes)**:
    For every dimension `d ≥ 1`, every shift `t < 2^d`, and every `f : ℕ → ℝ` with
    `f x ∈ [0, 1]` for `x < 2^d` and uniform mean `a`,
    `E_{U,V}[f(U) f(V) f(U ⊕ V ⊕ t)] ≤ T(a)`. -/
theorem prop_schur_opt {d : ℕ} {t : ℕ} (ht : t < 2 ^ d) (f : ℕ → ℝ)
    (hf : ∀ x < 2 ^ d, 0 ≤ f x ∧ f x ≤ 1) :
    let N : ℝ := (2 : ℝ) ^ d
    let a : ℝ := (∑ x ∈ Finset.range (2 ^ d), f x) / N
    (∑ x ∈ Finset.range (2 ^ d), ∑ y ∈ Finset.range (2 ^ d),
      f x * f y * f (x ^^^ y ^^^ t)) / N ^ 2 ≤ schurT a := by
  intro N a
  -- Step 0: Absorb shift t by replacing f with g(x) = f(x ^^^ t)
  set g : ℕ → ℝ := fun x => f (x ^^^ t)
  have hg : ∀ x < 2 ^ d, 0 ≤ g x ∧ g x ≤ 1 := fun x hx => hf _ (xor_lt_two_pow hx ht)
  have hmean_g : (∑ x ∈ Finset.range (2 ^ d), g x) / N = a := by
    congr 1
    apply Finset.sum_bij (fun x _ => x ^^^ t)
    · intro x hx; exact Finset.mem_range.mpr (xor_lt_two_pow (Finset.mem_range.mp hx) ht)
    · intro x1 _ x2 _ heq
      have := congrArg (· ^^^ t) heq; simpa [Nat.xor_assoc] using this
    · intro y hy
      refine ⟨y ^^^ t, Finset.mem_range.mpr (xor_lt_two_pow (Finset.mem_range.mp hy) ht), ?_⟩
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro x _; rfl
  have htriple_g :
      ∑ x ∈ Finset.range (2 ^ d), ∑ y ∈ Finset.range (2 ^ d), f x * f y * f (x ^^^ y ^^^ t) =
      ∑ x ∈ Finset.range (2 ^ d), ∑ y ∈ Finset.range (2 ^ d), g x * g y * g (x ^^^ y) := by
    symm
    apply Finset.sum_bij (fun x _ => x ^^^ t)
    · intro x hx; exact Finset.mem_range.mpr (xor_lt_two_pow (Finset.mem_range.mp hx) ht)
    · intro x1 _ x2 _ heq; have := congrArg (· ^^^ t) heq; simpa [Nat.xor_assoc] using this
    · intro y hy
      refine ⟨y ^^^ t, Finset.mem_range.mpr (xor_lt_two_pow (Finset.mem_range.mp hy) ht), ?_⟩
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro x hx
      apply Finset.sum_bij (fun y _ => y ^^^ t)
      · intro y hy; exact Finset.mem_range.mpr (xor_lt_two_pow (Finset.mem_range.mp hy) ht)
      · intro y1 _ y2 _ heq; have := congrArg (· ^^^ t) heq; simpa [Nat.xor_assoc] using this
      · intro z hz
        refine ⟨z ^^^ t, Finset.mem_range.mpr (xor_lt_two_pow (Finset.mem_range.mp hz) ht), ?_⟩
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · intro y hy
        simp only [g]
        have hxor : (x ^^^ t) ^^^ (y ^^^ t) ^^^ t = (x ^^^ y) ^^^ t := by
          have : (x ^^^ t) ^^^ (y ^^^ t) = x ^^^ y := by
            calc (x ^^^ t) ^^^ (y ^^^ t) = (x ^^^ y) ^^^ (t ^^^ t) := by
                  rw [Nat.xor_assoc, Nat.xor_comm t (y ^^^ t), Nat.xor_assoc, Nat.xor_comm t t,
                      ← Nat.xor_assoc]
              _ = x ^^^ y := by rw [Nat.xor_self, Nat.xor_zero]
          rw [this]
        rw [hxor]
  rw [htriple_g]
  have ha0 : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun x hx => (hf x (Finset.mem_range.mp hx)).1) (by positivity)
  have ha1 : a ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < N)]
    calc ∑ x ∈ Finset.range (2 ^ d), f x
        ≤ ∑ _x ∈ Finset.range (2 ^ d), (1 : ℝ) :=
          Finset.sum_le_sum fun x hx => (hf x (Finset.mem_range.mp hx)).2
      _ = N := by simp [N]
  -- For every h : ℕ, show LHS ≤ schurT a + 3 / M + 3 / (2 * √M) where M = 2^(d+h)
  suffices hbound : ∀ h : ℕ,
      (∑ x ∈ Finset.range (2 ^ d), ∑ y ∈ Finset.range (2 ^ d), g x * g y * g (x ^^^ y)) / N ^ 2 ≤
      schurT a + 3 / (2 : ℝ) ^ (d + h) + 3 / (2 * Real.sqrt ((2 : ℝ) ^ (d + h))) by
    by_contra hlt; push_neg at hlt
    set ε := (∑ x ∈ Finset.range (2 ^ d), ∑ y ∈ Finset.range (2 ^ d), g x * g y * g (x ^^^ y)) / N ^ 2 - schurT a
    have hε : 0 < ε := by linarith
    -- Pick h large enough that 3 / 2^(d+h) + 3 / (2 √(2^(d+h))) < ε
    obtain ⟨h, hh⟩ := exists_nat_gt ((6 / ε) ^ 2)
    have h2dh : ((h : ℝ)) < (2 : ℝ) ^ (d + h) := by
      calc (h : ℝ) < (2 : ℝ) ^ h := by exact_mod_cast Nat.lt_two_pow_self
        _ ≤ (2 : ℝ) ^ (d + h) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left h d)
    have hM_gt : (6 / ε) ^ 2 < (2 : ℝ) ^ (d + h) := lt_trans hh h2dh
    have hsqrt_gt : 6 / ε < Real.sqrt ((2 : ℝ) ^ (d + h)) := by
      rw [Real.lt_sqrt (by positivity)]; exact hM_gt
    have hM_pos : (0 : ℝ) < (2 : ℝ) ^ (d + h) := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ (d + h)) := Real.sqrt_pos.mpr hM_pos
    have hsqrt_le_M : Real.sqrt ((2 : ℝ) ^ (d + h)) ≤ (2 : ℝ) ^ (d + h) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + h) := one_le_pow₀ (by norm_num)
      have hsq : (2 : ℝ) ^ (d + h) ≤ ((2 : ℝ) ^ (d + h)) ^ 2 := by nlinarith
      exact Real.sqrt_le_iff.mpr ⟨hM_pos.le, hsq⟩
    have hterm1 : 3 / (2 : ℝ) ^ (d + h) ≤ 3 / Real.sqrt ((2 : ℝ) ^ (d + h)) :=
      div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le_M
    have hterm2 : 3 / Real.sqrt ((2 : ℝ) ^ (d + h)) + 3 / (2 * Real.sqrt ((2 : ℝ) ^ (d + h))) < ε := by
      have hsum : 3 / Real.sqrt ((2 : ℝ) ^ (d + h)) + 3 / (2 * Real.sqrt ((2 : ℝ) ^ (d + h))) =
          (9 / 2) / Real.sqrt ((2 : ℝ) ^ (d + h)) := by field_simp [hsqrt_pos.ne']; ring
      rw [hsum, div_lt_iff₀ hsqrt_pos]
      have := (div_lt_iff₀ hε).mp hsqrt_gt
      linarith
    have hb := hbound h
    linarith
  intro h
  -- Product space Finset.range (2^(d+h)) with projection z ↦ z % 2^d
  set M_nat : ℕ := 2 ^ (d + h)
  set M : ℝ := (2 : ℝ) ^ (d + h)
  have hM_pos : 0 < M := by positivity
  set p : ℕ → ℝ := fun z => g (z % 2 ^ d)
  have hp_bds : ∀ z < M_nat, 0 ≤ p z ∧ p z ≤ 1 := fun z _ => hg _ (Nat.mod_lt z (by positivity))
  -- Product Bernoulli probability weight on subsets A ⊆ range M_nat
  let w : Finset ℕ → ℝ := fun A =>
    ∏ z ∈ Finset.range M_nat, if z ∈ A then p z else 1 - p z
  have hw_nn : ∀ A, 0 ≤ w A := fun A =>
    Finset.prod_nonneg fun z hz => by
      have h1 := hp_bds z (Finset.mem_range.mp hz)
      split_ifs <;> linarith
  -- Helper: sum of w A over all A ∈ (range M_nat).powerset where S ⊆ A and T disjoint A
  -- Specifically, ∑_{A ⊆ R} ∏_{z ∈ R} (if z ∈ A then f z else g z) = ∏_{z ∈ R} (f z + g z)
  have hprod_sum : ∀ (R : Finset ℕ) (f1 f2 : ℕ → ℝ),
      ∑ A ∈ R.powerset, ∏ z ∈ R, (if z ∈ A then f1 z else f2 z) =
      ∏ z ∈ R, (f1 z + f2 z) := by
    intro R f1 f2
    induction R using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha]
      · have h1 : ∑ A ∈ s.powerset, ∏ z ∈ insert a s, (if z ∈ A then f1 z else f2 z) =
            f2 a * ∑ A ∈ s.powerset, ∏ z ∈ s, (if z ∈ A then f1 z else f2 z) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro A hA
          have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
          rw [Finset.prod_insert ha, if_neg haA]
        have h2 : ∑ A ∈ s.powerset.image (insert a), ∏ z ∈ insert a s, (if z ∈ A then f1 z else f2 z) =
            f1 a * ∑ A ∈ s.powerset, ∏ z ∈ s, (if z ∈ A then f1 z else f2 z) := by
          rw [Finset.sum_image, Finset.mul_sum]
          · apply Finset.sum_congr rfl; intro A hA
            have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
            rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a A)]
            congr 1; apply Finset.prod_congr rfl; intro z hz
            have hne : z ≠ a := fun h => ha (h ▸ hz)
            simp [hne]
          · intro A1 hA1 A2 hA2 heq
            have h1' : a ∉ A1 := fun h => ha (Finset.mem_powerset.mp hA1 h)
            have h2' : a ∉ A2 := fun h => ha (Finset.mem_powerset.mp hA2 h)
            have := congrArg (fun X => X.erase a) heq
            simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
        rw [h1, h2, ih]; ring
      · rw [Finset.disjoint_left]
        intro A hA1 hA2
        rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B))
  have hw_sum : ∑ A ∈ (Finset.range M_nat).powerset, w A = 1 := by
    simp only [w]
    rw [hprod_sum]
    exact Finset.prod_eq_one fun z _ => by ring
  -- Probability that a fixed subset S ⊆ range M_nat is contained in A is ∏_{z ∈ S} p z
  have hprob_subset : ∀ S : Finset ℕ, S ⊆ Finset.range M_nat →
      ∑ A ∈ (Finset.range M_nat).powerset, w A * (if S ⊆ A then 1 else 0) =
      ∏ z ∈ S, p z := by
    intro S hS
    have heq : ∀ A ∈ (Finset.range M_nat).powerset,
        w A * (if S ⊆ A then 1 else 0) =
        ∏ z ∈ Finset.range M_nat, (if z ∈ A then p z else if z ∈ S then 0 else 1 - p z) := by
      intro A _
      by_cases hSA : S ⊆ A
      · rw [if_pos hSA, mul_one]
        apply Finset.prod_congr rfl; intro z _
        by_cases hzA : z ∈ A
        · simp [hzA]
        · have hzS : z ∉ S := fun h => hzA (hSA h)
          simp [hzA, hzS]
      · rw [if_neg hSA, mul_zero]
        rw [Finset.not_subset] at hSA
        rcases hSA with ⟨z0, hz0S, hz0A⟩
        symm
        apply Finset.prod_eq_zero (hS hz0S)
        simp [hz0A, hz0S]
    rw [Finset.sum_congr rfl heq, hprod_sum]
    have hprod : ∏ z ∈ Finset.range M_nat, (p z + if z ∈ S then 0 else 1 - p z) =
        ∏ z ∈ Finset.range M_nat, (if z ∈ S then p z else 1) := by
      apply Finset.prod_congr rfl; intro z _; split_ifs <;> ring
    rw [hprod, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hS]
  -- Mean of p on range M_nat equals a
  have hmean_p : (∑ z ∈ Finset.range M_nat, p z) / M = a := by
    have hM_split : M_nat = 2 ^ d * 2 ^ h := by simp only [M_nat, pow_add]
    have hsum_p : ∑ z ∈ Finset.range M_nat, p z = (2 : ℝ) ^ h * ∑ x ∈ Finset.range (2 ^ d), g x := by
      have hbij : ∑ z ∈ Finset.range M_nat, p z =
          ∑ q ∈ Finset.range (2 ^ h) ×ˢ Finset.range (2 ^ d), g q.2 := by
        apply Finset.sum_bij (fun z _ => (z / 2 ^ d, z % 2 ^ d))
        · intro z hz
          rw [Finset.mem_range, hM_split] at hz
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)),
            Finset.mem_range.mpr (Nat.mod_lt z (by positivity))⟩
        · intro z1 _ z2 _ heq
          simp only [Prod.mk.injEq] at heq
          have h1 := Nat.div_add_mod z1 (2 ^ d)
          have h2 := Nat.div_add_mod z2 (2 ^ d)
          rw [heq.1, heq.2] at h1; omega
        · intro ⟨q1, r1⟩ hqr
          rcases Finset.mem_product.mp hqr with ⟨hq1, hr1⟩
          rw [Finset.mem_range] at hq1 hr1
          refine ⟨q1 * 2 ^ d + r1, ?_, ?_⟩
          · rw [Finset.mem_range, hM_split]
            have : q1 + 1 ≤ 2 ^ h := hq1
            nlinarith [pow_pos (by norm_num : 0 < 2) d]
          · simp [Nat.add_div_of_dvd_right (dvd_mul_left _ _),
              Nat.mul_div_cancel _ (pow_pos (by norm_num : 0 < 2) d),
              Nat.div_eq_of_lt hr1, Nat.mod_eq_of_lt hr1]
        · intro z _; rfl
      rw [hbij, Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum_p, ← hmean_g]
    simp only [M, N, pow_add]
    field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0), (by positivity : (2 : ℝ) ^ h ≠ 0)]
  -- E[D_h] = a and E[(D_h - a)^2] ≤ 1 / (4 M)
  have hED : ∑ A ∈ (Finset.range M_nat).powerset, w A * ((A.card : ℝ) / M) = a := by
    have hcard_sum : ∀ A ∈ (Finset.range M_nat).powerset,
        (A.card : ℝ) = ∑ z ∈ Finset.range M_nat, if ({z} : Finset ℕ) ⊆ A then (1 : ℝ) else 0 := by
      intro A hA
      simp only [Finset.singleton_subset_iff, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hA)]
    calc ∑ A ∈ (Finset.range M_nat).powerset, w A * ((A.card : ℝ) / M)
        = (∑ A ∈ (Finset.range M_nat).powerset, ∑ z ∈ Finset.range M_nat,
            w A * (if ({z} : Finset ℕ) ⊆ A then 1 else 0)) / M := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro A hA
          rw [← mul_div_assoc, hcard_sum A hA, Finset.mul_sum]
      _ = (∑ z ∈ Finset.range M_nat, p z) / M := by
          rw [Finset.sum_comm]
          congr 1; apply Finset.sum_congr rfl; intro z hz
          simpa using hprob_subset {z} (Finset.singleton_subset_iff.mpr hz)
      _ = a := hmean_p
  have hVarD : ∑ A ∈ (Finset.range M_nat).powerset, w A * ((A.card : ℝ) / M - a) ^ 2 ≤ 1 / (4 * M) := by
    have hE2 : ∑ A ∈ (Finset.range M_nat).powerset, w A * ((A.card : ℝ) ^ 2) =
        (∑ z ∈ Finset.range M_nat, p z) ^ 2 + ∑ z ∈ Finset.range M_nat, p z * (1 - p z) := by
      have hsq : ∀ A ∈ (Finset.range M_nat).powerset,
          (A.card : ℝ) ^ 2 = ∑ z1 ∈ Finset.range M_nat, ∑ z2 ∈ Finset.range M_nat,
            if ({z1, z2} : Finset ℕ) ⊆ A then (1 : ℝ) else 0 := by
        intro A hA
        have hc : (A.card : ℝ) = ∑ z ∈ Finset.range M_nat, if z ∈ A then (1 : ℝ) else 0 := by
          simp [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hA)]
        rw [sq, hc, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro z1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z2 _
        by_cases h1 : z1 ∈ A <;> by_cases h2 : z2 ∈ A <;> simp [h1, h2, Finset.insert_subset_iff]
      calc ∑ A ∈ (Finset.range M_nat).powerset, w A * ((A.card : ℝ) ^ 2)
          = ∑ z1 ∈ Finset.range M_nat, ∑ z2 ∈ Finset.range M_nat,
              ∑ A ∈ (Finset.range M_nat).powerset, w A * (if ({z1, z2} : Finset ℕ) ⊆ A then 1 else 0) := by
            have h1 : ∑ A ∈ (Finset.range M_nat).powerset, w A * ((A.card : ℝ) ^ 2) =
                ∑ A ∈ (Finset.range M_nat).powerset, ∑ z1 ∈ Finset.range M_nat, ∑ z2 ∈ Finset.range M_nat,
                  w A * (if ({z1, z2} : Finset ℕ) ⊆ A then 1 else 0) := by
              apply Finset.sum_congr rfl; intro A hA
              rw [hsq A hA, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro z1 _; rw [Finset.mul_sum]
            rw [h1, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z1 _
            rw [Finset.sum_comm]
        _ = ∑ z1 ∈ Finset.range M_nat, ∑ z2 ∈ Finset.range M_nat,
              if z1 = z2 then p z1 else p z1 * p z2 := by
            apply Finset.sum_congr rfl; intro z1 hz1
            apply Finset.sum_congr rfl; intro z2 hz2
            rw [hprob_subset {z1, z2} (Finset.insert_subset hz1 (Finset.singleton_subset_iff.mpr hz2))]
            by_cases heq : z1 = z2
            · subst heq; simp
            · rw [if_neg heq, Finset.prod_pair heq]
        _ = (∑ z ∈ Finset.range M_nat, p z) ^ 2 + ∑ z ∈ Finset.range M_nat, p z * (1 - p z) := by
            have hsplit : ∀ z1 ∈ Finset.range M_nat,
                ∑ z2 ∈ Finset.range M_nat, (if z1 = z2 then p z1 else p z1 * p z2) =
                p z1 * (∑ z2 ∈ Finset.range M_nat, p z2) + p z1 * (1 - p z1) := by
              intro z1 hz1
              have h1 : ∑ z2 ∈ Finset.range M_nat, (if z1 = z2 then p z1 else p z1 * p z2) =
                  ∑ z2 ∈ Finset.range M_nat, (p z1 * p z2 + if z1 = z2 then p z1 * (1 - p z1) else 0) := by
                apply Finset.sum_congr rfl; intro z2 _; split_ifs with h <;> [subst h; skip] <;> ring
              rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, if_pos hz1]
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, sq]
    have hvar_eq : ∑ A ∈ (Finset.range M_nat).powerset, w A * ((A.card : ℝ) / M - a) ^ 2 =
        (∑ z ∈ Finset.range M_nat, p z * (1 - p z)) / M ^ 2 := by
      have hexp : ∀ A, w A * ((A.card : ℝ) / M - a) ^ 2 =
          w A * (A.card : ℝ) ^ 2 / M ^ 2 - 2 * a * (w A * ((A.card : ℝ) / M)) + a ^ 2 * w A := by
        intro A; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, hE2, hED, hw_sum]
      have hsp : ∑ z ∈ Finset.range M_nat, p z = a * M := by rw [← hmean_p, div_mul_cancel₀ _ hM_pos.ne']
      rw [hsp]; field_simp [hM_pos.ne']; ring
    rw [hvar_eq]
    calc (∑ z ∈ Finset.range M_nat, p z * (1 - p z)) / M ^ 2
        ≤ (∑ _z ∈ Finset.range M_nat, (1 / 4 : ℝ)) / M ^ 2 := by
          gcongr with z hz
          nlinarith [sq_nonneg (p z - 1 / 2)]
      _ = 1 / (4 * M) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : (M_nat : ℝ) = M := by simp [M_nat, M]
          rw [this]; field_simp [hM_pos.ne']
  -- E[|D_h - a|] ≤ √(1 / (4 M)) = 1 / (2 √M)
  have hEabs : ∑ A ∈ (Finset.range M_nat).powerset, w A * |(A.card : ℝ) / M - a| ≤
      1 / (2 * Real.sqrt M) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M_nat).powerset
      (fun A => Real.sqrt (w A))
      (fun A => Real.sqrt (w A) * |(A.card : ℝ) / M - a|)
    have hlhs : ∑ A ∈ (Finset.range M_nat).powerset,
        Real.sqrt (w A) * (Real.sqrt (w A) * |(A.card : ℝ) / M - a|) =
        ∑ A ∈ (Finset.range M_nat).powerset, w A * |(A.card : ℝ) / M - a| := by
      apply Finset.sum_congr rfl; intro A _
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn A)]
    have hrhs1 : ∑ A ∈ (Finset.range M_nat).powerset, (Real.sqrt (w A)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw_nn _)]; exact hw_sum
    have hrhs2 : ∑ A ∈ (Finset.range M_nat).powerset, (Real.sqrt (w A) * |(A.card : ℝ) / M - a|) ^ 2 =
        ∑ A ∈ (Finset.range M_nat).powerset, w A * ((A.card : ℝ) / M - a) ^ 2 := by
      apply Finset.sum_congr rfl; intro A _
      rw [mul_pow, Real.sq_sqrt (hw_nn A), sq_abs]
    rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
    have hsq_le : (∑ A ∈ (Finset.range M_nat).powerset, w A * |(A.card : ℝ) / M - a|) ^ 2 ≤
        (1 / (2 * Real.sqrt M)) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hM_pos.le]
      linarith
    have hnn : 0 ≤ ∑ A ∈ (Finset.range M_nat).powerset, w A * |(A.card : ℝ) / M - a| :=
      Finset.sum_nonneg fun A _ => mul_nonneg (hw_nn A) (abs_nonneg _)
    have hrhs_nn : 0 ≤ 1 / (2 * Real.sqrt M) := by positivity
    nlinarith [sq_nonneg ((∑ A ∈ (Finset.range M_nat).powerset, w A * |(A.card : ℝ) / M - a|) - 1 / (2 * Real.sqrt M))]
  -- E[T(D_h)] ≤ T(a) + 3 / (2 √M)
  have hET : ∑ A ∈ (Finset.range M_nat).powerset, w A * schurT ((A.card : ℝ) / M) ≤
      schurT a + 3 / (2 * Real.sqrt M) := by
    have h1 : ∑ A ∈ (Finset.range M_nat).powerset, w A * schurT ((A.card : ℝ) / M) - schurT a =
        ∑ A ∈ (Finset.range M_nat).powerset, w A * (schurT ((A.card : ℝ) / M) - schurT a) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    have h2 : ∑ A ∈ (Finset.range M_nat).powerset, w A * (schurT ((A.card : ℝ) / M) - schurT a) ≤
        3 * ∑ A ∈ (Finset.range M_nat).powerset, w A * |(A.card : ℝ) / M - a| := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro A hA
      have hA_le : (A.card : ℝ) / M ≤ 1 := by
        rw [div_le_one hM_pos]
        have h1 : A.card ≤ M_nat := (Finset.card_le_card (Finset.mem_powerset.mp hA)).trans (by simp)
        have h2 : (A.card : ℝ) ≤ (M_nat : ℝ) := Nat.cast_le.mpr h1
        have h3 : (M_nat : ℝ) = M := by simp [M_nat, M]
        linarith
      have hlip := schurT_lipschitz (div_nonneg (Nat.cast_nonneg _) hM_pos.le) hA_le ha0 ha1
      have hle := (le_abs_self _).trans hlip
      have := mul_le_mul_of_nonneg_left hle (hw_nn A)
      linarith
    have h3 : 3 * (1 / (2 * Real.sqrt M)) = 3 / (2 * Real.sqrt M) := by ring
    linarith
  -- E[schurCount A / M^2] ≤ E[T(D_h)]
  have hES_le_ET : ∑ A ∈ (Finset.range M_nat).powerset, w A * ((schurCount A : ℝ) / M ^ 2) ≤
      ∑ A ∈ (Finset.range M_nat).powerset, w A * schurT ((A.card : ℝ) / M) := by
    apply Finset.sum_le_sum; intro A hA
    apply mul_le_mul_of_nonneg_left _ (hw_nn A)
    exact schurCount_div_le_schurT A (fun x hx => Finset.mem_range.mp (Finset.mem_powerset.mp hA hx))
  -- Compare E[schurCount A / M^2] with E[g(U) g(V) g(U ⊕ V)] (differs only on at most 3M non-distinct pairs)
  have hES_eq :
      (∑ x ∈ Finset.range (2 ^ d), ∑ y ∈ Finset.range (2 ^ d), g x * g y * g (x ^^^ y)) / N ^ 2 ≤
      ∑ A ∈ (Finset.range M_nat).powerset, w A * ((schurCount A : ℝ) / M ^ 2) + 3 / M := by
    -- Express LHS as (1/M^2) ∑_{u, v < M_nat} p u * p v * p (u ^^^ v)
    have hlhs_lift :
        (∑ x ∈ Finset.range (2 ^ d), ∑ y ∈ Finset.range (2 ^ d), g x * g y * g (x ^^^ y)) / N ^ 2 =
        (∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat, p u * p v * p (u ^^^ v)) / M ^ 2 := by
      have hmod_xor : ∀ u v : ℕ, (u ^^^ v) % 2 ^ d = (u % 2 ^ d) ^^^ (v % 2 ^ d) := by
        intro u v
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
            Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hk : k < d <;> simp [hk]
      have hsum_lift : ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat, p u * p v * p (u ^^^ v) =
          ((2 : ℝ) ^ h) ^ 2 * ∑ x ∈ Finset.range (2 ^ d), ∑ y ∈ Finset.range (2 ^ d),
            g x * g y * g (x ^^^ y) := by
        have h1 : ∀ u ∈ Finset.range M_nat,
            ∑ v ∈ Finset.range M_nat, p u * p v * p (u ^^^ v) =
            (2 : ℝ) ^ h * ∑ y ∈ Finset.range (2 ^ d), g (u % 2 ^ d) * g y * g ((u % 2 ^ d) ^^^ y) := by
          intro u _
          have hM_split : M_nat = 2 ^ d * 2 ^ h := by simp only [M_nat, pow_add]
          have hbij : ∑ v ∈ Finset.range M_nat, p u * p v * p (u ^^^ v) =
              ∑ q ∈ Finset.range (2 ^ h) ×ˢ Finset.range (2 ^ d),
                g (u % 2 ^ d) * g q.2 * g ((u % 2 ^ d) ^^^ q.2) := by
            apply Finset.sum_bij (fun v _ => (v / 2 ^ d, v % 2 ^ d))
            · intro v hv
              rw [Finset.mem_range, hM_split] at hv
              exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)),
                Finset.mem_range.mpr (Nat.mod_lt v (by positivity))⟩
            · intro v1 _ v2 _ heq
              simp only [Prod.mk.injEq] at heq
              have h1 := Nat.div_add_mod v1 (2 ^ d); have h2 := Nat.div_add_mod v2 (2 ^ d)
              rw [heq.1, heq.2] at h1; omega
            · intro ⟨q1, r1⟩ hqr
              rcases Finset.mem_product.mp hqr with ⟨hq1, hr1⟩
              rw [Finset.mem_range] at hq1 hr1
              refine ⟨q1 * 2 ^ d + r1, ?_, ?_⟩
              · rw [Finset.mem_range, hM_split]; nlinarith [pow_pos (by norm_num : 0 < 2) d]
              · simp [Nat.add_div_of_dvd_right (dvd_mul_left _ _),
                  Nat.mul_div_cancel _ (pow_pos (by norm_num : 0 < 2) d),
                  Nat.div_eq_of_lt hr1, Nat.mod_eq_of_lt hr1]
            · intro v _; simp only [p, hmod_xor]
          rw [hbij, Finset.sum_product]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        have hM_split : M_nat = 2 ^ d * 2 ^ h := by simp only [M_nat, pow_add]
        have hbij2 : ∑ u ∈ Finset.range M_nat,
            (∑ y ∈ Finset.range (2 ^ d), g (u % 2 ^ d) * g y * g ((u % 2 ^ d) ^^^ y)) =
            ∑ q ∈ Finset.range (2 ^ h) ×ˢ Finset.range (2 ^ d),
              ∑ y ∈ Finset.range (2 ^ d), g q.2 * g y * g (q.2 ^^^ y) := by
          apply Finset.sum_bij (fun u _ => (u / 2 ^ d, u % 2 ^ d))
          · intro u hu
            rw [Finset.mem_range, hM_split] at hu
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)),
              Finset.mem_range.mpr (Nat.mod_lt u (by positivity))⟩
          · intro u1 _ u2 _ heq
            simp only [Prod.mk.injEq] at heq
            have h1 := Nat.div_add_mod u1 (2 ^ d); have h2 := Nat.div_add_mod u2 (2 ^ d)
            rw [heq.1, heq.2] at h1; omega
          · intro ⟨q1, r1⟩ hqr
            rcases Finset.mem_product.mp hqr with ⟨hq1, hr1⟩
            rw [Finset.mem_range] at hq1 hr1
            refine ⟨q1 * 2 ^ d + r1, ?_, ?_⟩
            · rw [Finset.mem_range, hM_split]; nlinarith [pow_pos (by norm_num : 0 < 2) d]
            · simp [Nat.add_div_of_dvd_right (dvd_mul_left _ _),
                Nat.mul_div_cancel _ (pow_pos (by norm_num : 0 < 2) d),
                Nat.div_eq_of_lt hr1, Nat.mod_eq_of_lt hr1]
          · intro u _; rfl
        rw [hbij2, Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      rw [hsum_lift]
      simp only [M, N, pow_add, mul_pow]
      field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0), (by positivity : (2 : ℝ) ^ h ≠ 0)]
    rw [hlhs_lift]
    -- Expand E[schurCount A] = ∑_{u, v < M_nat} P({u, v, u ^^^ v} ⊆ A)
    have hEschur : ∑ A ∈ (Finset.range M_nat).powerset, w A * (schurCount A : ℝ) =
        ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
          ∏ z ∈ ({u, v, u ^^^ v} : Finset ℕ), p z := by
      have hsc : ∀ A ∈ (Finset.range M_nat).powerset,
          (schurCount A : ℝ) = ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
            if ({u, v, u ^^^ v} : Finset ℕ) ⊆ A then (1 : ℝ) else 0 := by
        intro A hA
        unfold schurCount
        rw [Finset.card_filter, Finset.sum_product, Nat.cast_sum]
        have hsubA : A ⊆ Finset.range M_nat := Finset.mem_powerset.mp hA
        have h1 : ∀ u ∈ Finset.range M_nat,
            ∑ v ∈ Finset.range M_nat, (if ({u, v, u ^^^ v} : Finset ℕ) ⊆ A then (1 : ℝ) else 0) =
            if u ∈ A then ∑ v ∈ A, (if (u ^^^ v) ∈ A then (1 : ℝ) else 0) else 0 := by
          intro u _
          split_ifs with huA
          · rw [← Finset.sum_subset hsubA]
            · apply Finset.sum_congr rfl; intro v hvA
              simp [Finset.insert_subset_iff, huA, hvA]
            · intro v _ hvA; simp [Finset.insert_subset_iff, hvA]
          · apply Finset.sum_eq_zero; intro v _; simp [Finset.insert_subset_iff, huA]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_subset hsubA]
        · apply Finset.sum_congr rfl; intro u huA; rw [if_pos huA, Nat.cast_sum]
          apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
        · intro u _ huA; rw [if_neg huA]
      calc ∑ A ∈ (Finset.range M_nat).powerset, w A * (schurCount A : ℝ)
          = ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
              ∑ A ∈ (Finset.range M_nat).powerset, w A * (if ({u, v, u ^^^ v} : Finset ℕ) ⊆ A then 1 else 0) := by
            have h1 : ∑ A ∈ (Finset.range M_nat).powerset, w A * (schurCount A : ℝ) =
                ∑ A ∈ (Finset.range M_nat).powerset, ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
                  w A * (if ({u, v, u ^^^ v} : Finset ℕ) ⊆ A then 1 else 0) := by
              apply Finset.sum_congr rfl; intro A hA
              rw [hsc A hA, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
            rw [h1, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_comm]
        _ = ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
              ∏ z ∈ ({u, v, u ^^^ v} : Finset ℕ), p z := by
            apply Finset.sum_congr rfl; intro u hu
            apply Finset.sum_congr rfl; intro v hv
            apply hprob_subset
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hu
            · exact hv
            · exact Finset.mem_range.mpr (xor_lt_two_pow (Finset.mem_range.mp hu) (Finset.mem_range.mp hv))
    have hdiff_sum :
        ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
          (p u * p v * p (u ^^^ v) - ∏ z ∈ ({u, v, u ^^^ v} : Finset ℕ), p z) ≤ 3 * M := by
      -- Only nonzero when u = 0, v = 0, or u = v (at most 3 M_nat pairs), and each term ≤ 1
      have hterm : ∀ u ∈ Finset.range M_nat, ∀ v ∈ Finset.range M_nat,
          p u * p v * p (u ^^^ v) - ∏ z ∈ ({u, v, u ^^^ v} : Finset ℕ), p z ≤
          (if u = 0 then (1 : ℝ) else 0) + (if v = 0 then 1 else 0) + (if u = v then 1 else 0) := by
        intro u hu v hv
        by_cases hbad : u = 0 ∨ v = 0 ∨ u = v
        · have hb := hp_bds u (Finset.mem_range.mp hu)
          have hb2 := hp_bds v (Finset.mem_range.mp hv)
          have hb3 := hp_bds (u ^^^ v) (xor_lt_two_pow (Finset.mem_range.mp hu) (Finset.mem_range.mp hv))
          have hprod_nn : 0 ≤ ∏ z ∈ ({u, v, u ^^^ v} : Finset ℕ), p z :=
            Finset.prod_nonneg fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> [exact hb.1; exact hb2.1; exact hb3.1]
          have hmul_le : p u * p v * p (u ^^^ v) ≤ 1 := by
            have h12 : p u * p v ≤ 1 := by nlinarith
            nlinarith
          have hrhs_ge1 : (1 : ℝ) ≤ (if u = 0 then 1 else 0) + (if v = 0 then 1 else 0) + (if u = v then 1 else 0) := by
            rcases hbad with h1 | h2 | h3 <;> split_ifs <;> linarith
          linarith
        · push Not at hbad
          rcases hbad with ⟨h1, h2, h3⟩
          -- u, v, u ^^^ v are pairwise distinct!
          have hne1 : u ≠ u ^^^ v := by
            intro heq; apply h2
            have := congrArg (u ^^^ ·) heq; simpa [Nat.xor_assoc] using this.symm
          have hne2 : v ≠ u ^^^ v := by
            intro heq; apply h1
            have := congrArg (· ^^^ v) heq; simpa [Nat.xor_assoc] using this.symm
          have hprod3 : ∏ z ∈ ({u, v, u ^^^ v} : Finset ℕ), p z = p u * p v * p (u ^^^ v) := by
            rw [Finset.prod_insert (by simp [h3, hne1]),
                Finset.prod_insert (by simp [hne2]), Finset.prod_singleton, mul_assoc]
          simp [h1, h2, h3, hprod3]
      calc ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
              (p u * p v * p (u ^^^ v) - ∏ z ∈ ({u, v, u ^^^ v} : Finset ℕ), p z)
          ≤ ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
              ((if u = 0 then (1 : ℝ) else 0) + (if v = 0 then 1 else 0) + (if u = v then 1 else 0)) :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hterm u hu v hv
        _ = 3 * M := by
            simp_rw [Finset.sum_add_distrib]
            have h0M : 0 ∈ Finset.range M_nat := Finset.mem_range.mpr (by positivity)
            have h1 : ∑ u ∈ Finset.range M_nat, ∑ _v ∈ Finset.range M_nat, (if u = 0 then (1 : ℝ) else 0) = M := by
              simp [Finset.sum_ite_eq', h0M, M_nat, M]
            have h2 : ∑ _u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat, (if v = 0 then (1 : ℝ) else 0) = M := by
              simp [Finset.sum_ite_eq', h0M, M_nat, M]
            have h3 : ∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat, (if u = v then (1 : ℝ) else 0) = M := by
              have hinner : ∀ u ∈ Finset.range M_nat,
                  ∑ v ∈ Finset.range M_nat, (if u = v then (1 : ℝ) else 0) = 1 := by
                intro u hu; simp [Finset.sum_ite_eq, hu]
              rw [Finset.sum_congr rfl hinner]; simp [M_nat, M]
            rw [h1, h2, h3]; ring
    have hdiv : (∑ A ∈ (Finset.range M_nat).powerset, w A * ((schurCount A : ℝ) / M ^ 2)) =
        (∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
          ∏ z ∈ ({u, v, u ^^^ v} : Finset ℕ), p z) / M ^ 2 := by
      rw [← hEschur, Finset.sum_div]
      apply Finset.sum_congr rfl; intro A _; ring
    rw [hdiv]
    have hsub_le : (∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat, p u * p v * p (u ^^^ v)) -
        (∑ u ∈ Finset.range M_nat, ∑ v ∈ Finset.range M_nat,
          ∏ z ∈ ({u, v, u ^^^ v} : Finset ℕ), p z) ≤ 3 * M := by
      simp_rw [← Finset.sum_sub_distrib]; exact hdiff_sum
    have h3M : 3 * M / M ^ 2 = 3 / M := by field_simp [hM_pos.ne']
    have hdiv_le := div_le_div_of_nonneg_right hsub_le (sq_nonneg M)
    rw [sub_div, h3M] at hdiv_le
    linarith
  linarith

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds
