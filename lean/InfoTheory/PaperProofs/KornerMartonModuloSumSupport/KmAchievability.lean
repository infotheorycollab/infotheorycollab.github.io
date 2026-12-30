import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.LinearCode

/-!
# Achievability of `(H(Z), H(Z))` by one linear code used at both encoders (Körner–Marton 1979)
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known Real
open InfoTheory.Problems.KornerMartonModuloSum (moduloSumError IsModuloSumAchievable)

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

attribute [local instance] boolAddGroup

lemma and_add (r x y : Bool) : (r && (x + y)) = (r && x) + (r && y) := by
  cases r <;> cases x <;> cases y <;> rfl

/-- The linear map with rows `R j`. -/
def rowMap {n k : ℕ} (R : Fin k → Fin n → Bool) : (Fin n → Bool) →+ (Fin k → Bool) where
  toFun := fun x j => ∑ i, (R j i && x i)
  map_zero' := by
    funext j
    refine Finset.sum_eq_zero fun i _ => ?_
    exact Bool.and_false _
  map_add' := fun x y => by
    funext j
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => and_add _ _ _

lemma sgn_zero : sgn (0 : Bool) = 1 := rfl

lemma sum_row {n : ℕ} {w : Fin n → Bool} (hw : w ≠ 0) :
    ∑ r : Fin n → Bool, sgn (∑ i, (r i && w i)) = 0 := by
  have h : ∀ r : Fin n → Bool, sgn (∑ i, (r i && w i)) = ∏ i, sgn (r i && w i) := fun r =>
    mult_sum sgn sgn_zero sgn_add _ _
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i b => sgn (b && w i))]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hi' : w i = true := by
    cases hwi : w i
    · exact absurd hwi hi
    · rfl
  rw [hi', Fintype.sum_bool]; simp [sgn]

/-- A nonzero word is in the kernel of a fraction `2^(-k)` of all `k`-row maps. -/
lemma sum_rowMap {n k : ℕ} {w : Fin n → Bool} (hw : w ≠ 0) :
    ∑ R : Fin k → Fin n → Bool, (if rowMap R w = 0 then (1 : ℝ) else 0) = (2 ^ n / 2) ^ k := by
  classical
  have h : ∀ R : Fin k → Fin n → Bool, (if rowMap R w = 0 then (1 : ℝ) else 0) =
      ∏ j, (1 + sgn (∑ i, (R j i && w i))) / 2 := by
    intro R
    by_cases h0 : rowMap R w = 0
    · rw [ite_eq_left h0]
      refine (Finset.prod_eq_one fun j _ => ?_).symm
      have : ∑ i, (R j i && w i) = 0 := congrFun h0 j
      rw [this, sgn_zero]; norm_num
    · rw [ite_eq_right h0]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
      have hj' : ∑ i, (R j i && w i) = true := by
        cases hb : ∑ i, (R j i && w i)
        · exact absurd hb hj
        · rfl
      rw [hj']; simp [sgn]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (r : Fin n → Bool) =>
    (1 + sgn (∑ i, (r i && w i))) / 2)]
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_row hw]
  simp [div_pow]

/-- Random-coding bound: some linear map with `k` rows admits a syndrome decoder whose error is at
most `P(T^c) + |T| / 2^k`. -/
theorem exists_syndrome_code {n : ℕ} (k : ℕ) (q : ProbDist (Fin n → Bool))
    (T : Finset (Fin n → Bool)) :
    ∃ (A : (Fin n → Bool) →+ (Fin k → Bool)) (δ : (Fin k → Bool) → Fin n → Bool),
      ∑ z, q.pmf z * (if δ (A z) ≠ z then 1 else 0) ≤ (1 - ∑ z ∈ T, q.pmf z) + T.card / 2 ^ k := by
  classical
  let E : (Fin k → Fin n → Bool) → ℝ := fun R => ∑ z ∈ T, q.pmf z *
    ∑ z' ∈ T.filter (fun z' => z' ≠ z), (if rowMap R (z + z') = 0 then (1 : ℝ) else 0)
  have havg : ∑ R, E R ≤ ∑ _R : Fin k → Fin n → Bool, (T.card : ℝ) / 2 ^ k := by
    have h1 : ∑ R, E R = ∑ z ∈ T, q.pmf z * ∑ z' ∈ T.filter (fun z' => z' ≠ z),
        ((2 : ℝ) ^ n / 2) ^ k := by
      simp only [E]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun z' hz' => sum_rowMap fun h => ?_
      refine (Finset.mem_filter.1 hz').2 ?_
      have := congrArg (fun t => z + t) h
      simp only [← add_assoc, word_add_self, zero_add, add_zero] at this
      exact this
    rw [h1]
    have hN : (0 : ℝ) ≤ (2 ^ n / 2) ^ k := by positivity
    calc _ ≤ ∑ z ∈ T, q.pmf z * (T.card * ((2 : ℝ) ^ n / 2) ^ k) := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (q.nonneg z)
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hN
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 1 * (T.card * ((2 : ℝ) ^ n / 2) ^ k) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← q.sum_one]; exact Finset.sum_le_univ_sum_of_nonneg q.nonneg
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
            Nat.cast_ofNat, div_pow]
          field_simp
  obtain ⟨R, -, hR⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨fun _ _ => false,
    Finset.mem_univ _⟩ havg
  let δ : (Fin k → Bool) → Fin n → Bool := fun s =>
    if h : ∃ z' ∈ T, rowMap R z' = s then h.choose else 0
  refine ⟨rowMap R, δ, ?_⟩
  have hz : ∀ z ∈ T, (if δ (rowMap R z) ≠ z then (1 : ℝ) else 0) ≤
      ∑ z' ∈ T.filter (fun z' => z' ≠ z), (if rowMap R (z + z') = 0 then (1 : ℝ) else 0) := by
    intro z hzT
    have hnn : ∀ z' ∈ T.filter (fun z' => z' ≠ z),
        (0 : ℝ) ≤ if rowMap R (z + z') = 0 then (1 : ℝ) else 0 := fun _ _ => by split_ifs <;> simp
    split_ifs with h
    · have hex : ∃ z' ∈ T, rowMap R z' = rowMap R z := ⟨z, hzT, rfl⟩
      have hd : δ (rowMap R z) = hex.choose := dite_eq_left hex
      obtain ⟨h1, h2⟩ := hex.choose_spec
      rw [hd] at h
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (Finset.mem_filter.2 ⟨h1, h⟩))
      rw [map_add, h2, word_add_self]; simp
    · exact Finset.sum_nonneg hnn
  rw [← Finset.sum_add_sum_compl T]
  have h1 : ∑ z ∈ T, q.pmf z * (if δ (rowMap R z) ≠ z then (1 : ℝ) else 0) ≤ T.card / 2 ^ k :=
    (Finset.sum_le_sum fun z hzT => mul_le_mul_of_nonneg_left (hz z hzT) (q.nonneg z)).trans hR
  have h2 : ∑ z ∈ Tᶜ, q.pmf z * (if δ (rowMap R z) ≠ z then (1 : ℝ) else 0) ≤
      1 - ∑ z ∈ T, q.pmf z := by
    have h3 := Finset.sum_add_sum_compl T q.pmf
    rw [q.sum_one] at h3
    calc _ ≤ ∑ z ∈ Tᶜ, q.pmf z := Finset.sum_le_sum fun z _ => by
          refine mul_le_of_le_one_right (q.nonneg z) ?_; split_ifs <;> norm_num
      _ = _ := by linarith
  linarith

variable (P : ProbDist (Bool × Bool))

/-- Good linear syndrome codes for `Z^n` at any rate above `H(Z)`. -/
theorem exists_good_syndrome {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ (k : ℕ)
    (A : (Fin n → Bool) →+ (Fin k → Bool)) (δ : (Fin k → Bool) → Fin n → Bool),
    (k : ℝ) ≤ n * (entZ P + ε) ∧
      ∑ z, (zLaw (wordLaw P n)).pmf z * (if δ (A z) ≠ z then 1 else 0) ≤ ε := by
  set H := entZ P with hH
  have hH0 : 0 ≤ H := shannonEntropy_nonneg _
  have hlaw : ∀ n, zLaw (wordLaw P n) = iidDist (zLaw P) n := fun n =>
    probDist_ext fun z => wordLaw_zLaw P n z
  have ht1 : Filter.Tendsto (fun n : ℕ => varentropy (zLaw P) / ((n : ℝ) * (ε / 2) ^ 2))
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)) _
  have ht2 : Filter.Tendsto (fun n : ℕ => 2 * ((2 : ℝ) ^ (-(ε / 2))) ^ n) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) ^ (-(ε / 2))) (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).const_mul 2
    simpa using this
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (ht1.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 (ht2.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max 1 (max N1 N2), fun n hn => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hn)
  have h1 := hN1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h2 := hN2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hx0 : 0 ≤ n * (H + ε) := by positivity
  set k := ⌊(n : ℝ) * (H + ε)⌋₊ with hk
  obtain ⟨A, δ, hA⟩ := exists_syndrome_code k (iidDist (zLaw P) n)
    (weakTypicalSet (zLaw P) n (ε / 2))
  refine ⟨k, A, δ, Nat.floor_le hx0, ?_⟩
  rw [hlaw]
  refine hA.trans ?_
  have h3 := iidDist_prob_not_typical_le (zLaw P) hn1 (half_pos hε)
  have h4 : ((weakTypicalSet (zLaw P) n (ε / 2)).card : ℝ) / 2 ^ k ≤
      2 * ((2 : ℝ) ^ (-(ε / 2))) ^ n := by
    have h5 := weakTypicalSet_card_le (zLaw P) n (ε / 2)
    have h6 : shannonEntropy (zLaw P) = H := rfl
    rw [h6] at h5
    rw [div_le_iff₀ (by positivity)]
    refine h5.trans ?_
    have h7 : (n : ℝ) * (H + ε) < k + 1 := Nat.lt_floor_add_one _
    have h8 : (2 : ℝ) * ((2 : ℝ) ^ (-(ε / 2))) ^ n * 2 ^ k =
        (2 : ℝ) ^ (1 + -(ε / 2) * n + k) := by
      rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_mul two_pos.le,
        Real.rpow_natCast, Real.rpow_natCast]
    rw [h8]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    nlinarith
  linarith

lemma moduloSumError_eq_expect {n M₁ M₂ : ℕ} (enc₁ : (Fin n → Bool) → Fin M₁)
    (enc₂ : (Fin n → Bool) → Fin M₂) (dec : Fin M₁ × Fin M₂ → Fin n → Bool) :
    moduloSumError P n M₁ M₂ enc₁ enc₂ dec = ∑ t, (wordLaw P n).pmf t *
      (if dec (enc₁ t.1, enc₂ t.2) ≠ t.1 + t.2 then 1 else 0) := by
  classical
  unfold wordLaw
  rw [map_expect _ _ (fun t : (Fin n → Bool) × (Fin n → Bool) =>
    if dec (enc₁ t.1, enc₂ t.2) ≠ t.1 + t.2 then (1 : ℝ) else 0)]
  unfold moduloSumError
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [iidDist]
  rfl

/-- The error of the common linear code is the error of the syndrome decoder on `Z^n`. -/
lemma common_code_error {n k M : ℕ} (A : (Fin n → Bool) →+ (Fin k → Bool))
    (δ : (Fin k → Bool) → Fin n → Bool) (e : (Fin k → Bool) → Fin M) (d : Fin M → Fin k → Bool)
    (hde : ∀ s, d (e s) = s) :
    moduloSumError P n M M (fun x => e (A x)) (fun y => e (A y)) (fun s => δ (d s.1 + d s.2)) =
      ∑ z, (zLaw (wordLaw P n)).pmf z * (if δ (A z) ≠ z then 1 else 0) := by
  classical
  rw [moduloSumError_eq_expect]
  unfold zLaw
  rw [map_expect _ _ (fun z => if δ (A z) ≠ z then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hde, map_add]

/-- **Körner–Marton achievability** with a common linear encoder. -/
theorem affinely_achievable_entZ : IsAffinelyAchievable P (entZ P) (entZ P) := by
  intro ε hε N
  obtain ⟨N0, hN0⟩ := exists_good_syndrome P hε
  obtain ⟨k, A, δ, hk, herr⟩ := hN0 (max N N0) (le_max_right _ _)
  let e : (Fin k → Bool) ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq (by simp)
  have haff : IsAffineEncoder (fun x => e (A x)) := ⟨k, A, 0, e, fun x => by rw [add_zero]⟩
  have hlog : log2 ((2 ^ k : ℕ) : ℝ) = k := by
    have := log_two_pos.ne'
    simp [log2, log_pow, this]
  refine ⟨max N N0, le_max_left _ _, 2 ^ k, 2 ^ k, fun x => e (A x), fun y => e (A y),
    fun s => δ (e.symm s.1 + e.symm s.2), haff, haff, by rw [hlog]; exact hk,
    by rw [hlog]; exact hk, ?_⟩
  rw [common_code_error P A δ e e.symm fun s => e.symm_apply_apply s]
  exact herr

/-- `(H(Z), H(Z))` is achievable in the operational sense. -/
theorem achievable_entZ : IsModuloSumAchievable P (entZ P) (entZ P) := by
  refine ⟨shannonEntropy_nonneg _, shannonEntropy_nonneg _, fun ε hε => ?_⟩
  obtain ⟨N0, hN0⟩ := exists_good_syndrome P hε
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨k, A, δ, hk, herr⟩ := hN0 n hn
  intro M₁ M₂
  have hle : 2 ^ k ≤ M₁ := by
    refine le_trans (Nat.le_floor ?_) (le_max_right _ _)
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hk
  let e : (Fin k → Bool) ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq (by simp)
  let e' : (Fin k → Bool) → Fin M₁ := fun s => Fin.castLE hle (e s)
  let d : Fin M₁ → Fin k → Bool := Function.invFun e'
  have hinj : Function.Injective e' := (Fin.castLE_injective hle).comp e.injective
  refine ⟨fun x => e' (A x), fun y => e' (A y), fun s => δ (d s.1 + d s.2), ?_⟩
  exact (common_code_error P A δ e' d fun s => Function.leftInverse_invFun hinj s).trans_le herr

/-- Affine codes achieve sum rate `S` with vanishing error iff `S ≥ 2 H(Z)`, in the linear
region. -/
theorem affine_sum_rate_iff (h : InLinearRegion P) (S : ℝ) :
    (∃ R₁ R₂, R₁ + R₂ = S ∧ IsAffinelyAchievable P R₁ R₂) ↔ 2 * entZ P ≤ S := by
  constructor
  · rintro ⟨R₁, R₂, rfl, hR⟩; exact affine_sum_rate_ge h hR
  · intro hS
    refine ⟨S / 2, S / 2, by ring, fun ε hε N => ?_⟩
    obtain ⟨n, hn, M₁, M₂, e₁, e₂, d, h1, h2, h3, h4, h5⟩ := affinely_achievable_entZ P ε hε N
    have hmono : (n : ℝ) * (entZ P + ε) ≤ n * (S / 2 + ε) :=
      mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg
    exact ⟨n, hn, M₁, M₂, e₁, e₂, d, h1, h2, h3.trans hmono, h4.trans hmono, h5⟩

end InfoTheory.PaperProofs.KornerMartonModuloSum
