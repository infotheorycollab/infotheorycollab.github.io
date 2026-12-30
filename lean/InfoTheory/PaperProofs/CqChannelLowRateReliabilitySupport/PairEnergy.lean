import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Codes
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryAsymp

/-!
# Finite-blocklength facts about the minimal pair energy `S^*(n, M)` (Lemma 2, finite part)

* `SStar_le_sub`: a sublist of size `k` has normalized energy at least `S^*(n,k)`.
* `exists_sub_le`: greedy removal; every list of size `m` has a sublist of any size
  `1 ≤ K ≤ m` with no larger normalized pair energy.
* `SStar_mono`: `S^*(n, K) ≤ S^*(n, M)` for `1 ≤ K ≤ M`.
* `SStar_shift`: puncturing `k` coordinates, `S^*(n, K) z_lo^k ≤ S^*(n+k, M)` for `K ≤ M`.
* `SStar_ge`: `S^*(n, M) ≥ (M-1)/2 · z_lo^n`.
* `SStar_le_random`: random coding, `S^*(n, M) ≤ (M-1)/2 · Q(P)^n`,
  `Q(P) = ∑_{x,y} P_x P_y z_{xy}`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} (W : CQChannel X d)

/-- Unordered pair sum `∑_{i<j ∈ U} e^{-d_{ij}}` of a list over a set of indices. -/
noncomputable def pairSum {n M : ℕ} (L : Fin M → Fin n → X) (U : Finset (Fin M)) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ U, if i < j then affProd W (L i) (L j) else 0

lemma pairEnergy_eq_pairSum {n M : ℕ} (L : Fin M → Fin n → X) :
    pairEnergy W L = (1 / (M : ℝ)) * pairSum W L Finset.univ := rfl

lemma pairSum_nonneg {n M : ℕ} (L : Fin M → Fin n → X) (U : Finset (Fin M)) :
    0 ≤ pairSum W L U :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact affProd_nonneg W _ _
    · exact le_rfl

lemma pairEnergy_bddBelow {n M : ℕ} :
    BddBelow (Set.range fun L : Fin M → Fin n → X => pairEnergy W L) :=
  ⟨0, by rintro _ ⟨L, rfl⟩; exact pairEnergy_nonneg W L⟩

lemma SStar_le_pairEnergy {n M : ℕ} (L : Fin M → Fin n → X) : SStar W n M ≤ pairEnergy W L :=
  ciInf_le (pairEnergy_bddBelow W) L

lemma SStar_nonneg {n M : ℕ} : 0 ≤ SStar W n M :=
  Real.iInf_nonneg fun L => pairEnergy_nonneg W L

/-- An optimal list exists. -/
lemma exists_opt [Nonempty X] (n M : ℕ) :
    ∃ L : Fin M → Fin n → X, pairEnergy W L = SStar W n M := by
  obtain ⟨L, -, hL⟩ := Finset.exists_min_image Finset.univ (fun L : Fin M → Fin n → X =>
    pairEnergy W L) Finset.univ_nonempty
  refine ⟨L, le_antisymm ?_ (SStar_le_pairEnergy W L)⟩
  exact le_ciInf fun L' => hL L' (Finset.mem_univ _)

/-- A sublist of size `k` has normalized pair energy at least `S^*(n, k)`. -/
lemma SStar_le_sub {n M k : ℕ} (L : Fin M → Fin n → X) (U : Finset (Fin M)) (hU : U.card = k) :
    SStar W n k ≤ pairSum W L U / k := by
  set e := U.orderEmbOfFin hU
  refine (SStar_le_pairEnergy W (fun a => L (e a))).trans_eq ?_
  unfold pairEnergy pairSum
  rw [one_div_mul_eq_div]
  congr 1
  have hmap : Finset.univ.map e.toEmbedding = U := Finset.map_orderEmbOfFin_univ U hU
  conv_rhs => rw [← hmap]
  simp only [Finset.sum_map, RelEmbedding.coe_toEmbedding, OrderEmbedding.lt_iff_lt]

/-- Removing one index: `∑_{a ∈ U} pairSum(U \ a) ≤ (|U| - 1) pairSum(U)`. -/
lemma sum_pairSum_erase_le {n M : ℕ} (L : Fin M → Fin n → X) (U : Finset (Fin M)) :
    ∑ a ∈ U, pairSum W L (U.erase a) ≤ ((U.card : ℝ) - 1) * pairSum W L U := by
  set f : Fin M → Fin M → ℝ := fun i j => if i < j then affProd W (L i) (L j) else 0
  have hf : ∀ i j, 0 ≤ f i j := fun i j => by
    simp only [f]; split_ifs
    · exact affProd_nonneg W _ _
    · exact le_rfl
  set F : Fin M → ℝ := fun i => ∑ j ∈ U, f i j
  have h1 : ∀ a ∈ U, pairSum W L (U.erase a) ≤ ∑ i ∈ U.erase a, F i := by
    intro a _
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a U)
      (fun j _ _ => hf i j)
  have h2 : ∀ a ∈ U, ∑ i ∈ U.erase a, F i = pairSum W L U - F a := by
    intro a ha
    rw [Finset.sum_erase_eq_sub ha]; rfl
  calc ∑ a ∈ U, pairSum W L (U.erase a) ≤ ∑ a ∈ U, (pairSum W L U - F a) :=
        Finset.sum_le_sum fun a ha => (h1 a ha).trans_eq (h2 a ha)
    _ = (U.card : ℝ) * pairSum W L U - pairSum W L U := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rfl
    _ = ((U.card : ℝ) - 1) * pairSum W L U := by ring

/-- Greedy removal: some index can be removed without increasing the normalized energy. -/
lemma exists_erase_le {n M : ℕ} (L : Fin M → Fin n → X) (U : Finset (Fin M)) {m : ℕ}
    (hU : U.card = m + 1) (hm : 1 ≤ m) :
    ∃ a ∈ U, pairSum W L (U.erase a) / m ≤ pairSum W L U / (m + 1) := by
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hS := sum_pairSum_erase_le W L U
  rw [hU] at hS; push_cast at hS
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hne (f := fun a => pairSum W L (U.erase a))
    (g := fun _ => (m : ℝ) / (m + 1) * pairSum W L U) (by
      rw [Finset.sum_const, nsmul_eq_mul, hU]; push_cast
      calc _ ≤ ((m : ℝ) + 1 - 1) * pairSum W L U := hS
        _ = _ := by field_simp; ring)
  refine ⟨a, ha, ?_⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_le_div_iff₀ hm' (by positivity)]
  calc pairSum W L (U.erase a) * (m + 1) ≤ (m : ℝ) / (m + 1) * pairSum W L U * (m + 1) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = pairSum W L U * m := by field_simp

/-- Every list has sublists of every size `1 ≤ K ≤ |U|` with no larger normalized energy. -/
lemma exists_sub_le {n M : ℕ} (L : Fin M → Fin n → X) :
    ∀ (m : ℕ) (U : Finset (Fin M)), U.card = m → ∀ K : ℕ, 1 ≤ K → K ≤ m →
      ∃ V ⊆ U, V.card = K ∧ pairSum W L V / K ≤ pairSum W L U / m := by
  intro m
  induction m with
  | zero => intro U _ K hK hKm; omega
  | succ m ih =>
    intro U hU K hK hKm
    rcases Nat.lt_or_ge K (m + 1) with hlt | hge
    · have hm : 1 ≤ m := by omega
      obtain ⟨a, ha, hle⟩ := exists_erase_le W L U hU hm
      have hcard : (U.erase a).card = m := by rw [Finset.card_erase_of_mem ha, hU]; rfl
      obtain ⟨V, hVU, hVc, hV⟩ := ih (U.erase a) hcard K hK (by omega)
      refine ⟨V, hVU.trans (Finset.erase_subset a U), hVc, hV.trans ?_⟩
      push_cast; exact hle
    · have : K = m + 1 := by omega
      subst this
      exact ⟨U, subset_rfl, hU, le_rfl⟩

/-- `S^*(n, ·)` is nondecreasing: `S^*(n, K) ≤ S^*(n, M)` for `1 ≤ K ≤ M`. -/
theorem SStar_mono [Nonempty X] {n K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) :
    SStar W n K ≤ SStar W n M := by
  obtain ⟨L, hL⟩ := exists_opt W n M
  obtain ⟨V, -, hVc, hV⟩ := exists_sub_le W L M Finset.univ (by simp) K hK hKM
  calc SStar W n K ≤ pairSum W L V / K := SStar_le_sub W L V hVc
    _ ≤ pairSum W L Finset.univ / M := hV
    _ = pairEnergy W L := by rw [pairEnergy_eq_pairSum, one_div_mul_eq_div]
    _ = SStar W n M := hL

/-! ## Puncturing -/

/-- Truncation of a word of length `n + k` to its first `n` coordinates. -/
def trunc {n k : ℕ} (w : Fin (n + k) → X) : Fin n → X := fun t => w (Fin.castAdd k t)

lemma affProd_trunc {zlo : ℝ} (hz0 : 0 ≤ zlo) (hz : ∀ x y, zlo ≤ affinity W x y) {n k : ℕ}
    (u v : Fin (n + k) → X) : affProd W (trunc u) (trunc v) * zlo ^ k ≤ affProd W u v := by
  unfold affProd trunc
  rw [Fin.prod_univ_add]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun t _ => affinity_nonneg W _ _)
  calc zlo ^ k = ∏ _t : Fin k, zlo := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hz0) (fun t _ => hz _ _)

lemma pairEnergy_trunc {zlo : ℝ} (hz0 : 0 ≤ zlo) (hz : ∀ x y, zlo ≤ affinity W x y) {n k M : ℕ}
    (L : Fin M → Fin (n + k) → X) :
    pairEnergy W (fun i => trunc (L i)) * zlo ^ k ≤ pairEnergy W L := by
  unfold pairEnergy
  rw [mul_comm, ← mul_assoc, mul_comm (zlo ^ k), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · rw [mul_comm]; exact affProd_trunc W hz0 hz _ _
  · simp

/-- Puncturing: `S^*(n, M) z_lo^k ≤ S^*(n+k, M)`. -/
theorem SStar_trunc [Nonempty X] {zlo : ℝ} (hz0 : 0 ≤ zlo) (hz : ∀ x y, zlo ≤ affinity W x y)
    (n k M : ℕ) : SStar W n M * zlo ^ k ≤ SStar W (n + k) M := by
  obtain ⟨L, hL⟩ := exists_opt W (n + k) M
  rw [← hL]
  exact (mul_le_mul_of_nonneg_right (SStar_le_pairEnergy W _) (by positivity)).trans
    (pairEnergy_trunc W hz0 hz L)

/-- Puncturing and sub-listing: `S^*(n, K) z_lo^k ≤ S^*(n+k, M)` for `1 ≤ K ≤ M`. -/
theorem SStar_shift [Nonempty X] {zlo : ℝ} (hz0 : 0 ≤ zlo) (hz : ∀ x y, zlo ≤ affinity W x y)
    {n k K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) : SStar W n K * zlo ^ k ≤ SStar W (n + k) M :=
  (mul_le_mul_of_nonneg_right (SStar_mono W hK hKM) (by positivity)).trans
    (SStar_trunc W hz0 hz n k M)

/-! ## Two-sided bounds -/

/-- Number of pairs `i < j` in `Fin M`. -/
lemma sum_pairs_one (M : ℕ) :
    (∑ i : Fin M, ∑ j : Fin M, if i < j then (1 : ℝ) else 0) = M * ((M : ℝ) - 1) / 2 := by
  have h := sum_erase_eq_two_mul (Finset.univ : Finset (Fin M)) (fun _ _ => (1 : ℝ))
    (fun _ _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
  have h2 : ∀ i : Fin M, (∑ j : Fin M, if i < j then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun j => i < j).card : ℝ) := by
    intro i; rw [← Finset.sum_filter]; simp
  simp only [h2]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM]; simp
  rw [this] at h
  linarith

lemma affProd_ge {zlo : ℝ} (hz0 : 0 ≤ zlo) (hz : ∀ x y, zlo ≤ affinity W x y) {n : ℕ}
    (u v : Fin n → X) : zlo ^ n ≤ affProd W u v := by
  unfold affProd
  calc zlo ^ n = ∏ _t : Fin n, zlo := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hz0) (fun t _ => hz _ _)

/-- `S^*(n, M) ≥ (M-1)/2 · z_lo^n`. -/
theorem SStar_ge [Nonempty X] {zlo : ℝ} (hz0 : 0 ≤ zlo) (hz : ∀ x y, zlo ≤ affinity W x y)
    {n M : ℕ} (hM : 0 < M) : ((M : ℝ) - 1) / 2 * zlo ^ n ≤ SStar W n M := by
  refine le_ciInf fun L => ?_
  unfold pairEnergy
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have : (M : ℝ) * ((M : ℝ) - 1) / 2 * zlo ^ n ≤
      ∑ i : Fin M, ∑ j : Fin M, if i < j then affProd W (L i) (L j) else 0 := by
    rw [← sum_pairs_one M, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · rw [one_mul]; exact affProd_ge W hz0 hz _ _
    · simp
  calc ((M : ℝ) - 1) / 2 * zlo ^ n = (1 / (M : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1) / 2 * zlo ^ n) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-! ## Random coding -/

/-- Product weight `∏_k π(L k)` of a list. -/
noncomputable def listWt {Y : Type*} {M : ℕ} (π : Y → ℝ) (L : Fin M → Y) : ℝ := ∏ k, π (L k)

lemma sum_listWt {Y : Type*} [Fintype Y] (π : Y → ℝ) (hπ : ∑ y, π y = 1) (M : ℕ) :
    ∑ L : Fin M → Y, listWt π L = 1 := by
  unfold listWt
  rw [← Fintype.prod_sum (fun (_ : Fin M) (y : Y) => π y)]
  simp [hπ]

/-- Two-coordinate marginal of the product weight. -/
lemma sum_listWt_pair {Y : Type*} [Fintype Y] [DecidableEq Y] (π : Y → ℝ)
    (hπ : ∑ y, π y = 1) {M : ℕ} {i j : Fin M} (hij : i ≠ j) (f : Y → Y → ℝ) :
    ∑ L : Fin M → Y, listWt π L * f (L i) (L j) = ∑ y, ∑ y', π y * π y' * f y y' := by
  set ψ : Y → Y → Fin M → Y → ℝ := fun y y' k w =>
    π w * (if k = i then (if w = y then 1 else 0) else 1) *
      (if k = j then (if w = y' then 1 else 0) else 1)
  have hprod : ∀ (y y' : Y) (L : Fin M → Y), ∏ k, ψ y y' k (L k) =
      listWt π L * ((if L i = y then 1 else 0) * (if L j = y' then 1 else 0)) := by
    intro y y' L
    simp only [ψ, Finset.prod_mul_distrib, listWt]
    rw [Finset.prod_ite_eq' Finset.univ i (fun k => if L k = y then (1 : ℝ) else 0),
      Finset.prod_ite_eq' Finset.univ j (fun k => if L k = y' then (1 : ℝ) else 0)]
    simp only [Finset.mem_univ, ite_true]; ring
  have hsum : ∀ (y y' : Y) (k : Fin M), ∑ w, ψ y y' k w =
      (if k = i then π y else 1) * (if k = j then π y' else 1) := by
    intro y y' k
    by_cases hki : k = i
    · have hkj : k ≠ j := hki ▸ hij
      simp [ψ, hki, hkj.symm, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [ψ, hki]
      · simp [ψ, hki, hkj, hπ]
  have hfin : ∀ y y', ∑ L : Fin M → Y, ∏ k, ψ y y' k (L k) = π y * π y' := by
    intro y y'
    rw [← Fintype.prod_sum (fun k w => ψ y y' k w)]
    simp only [hsum, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' Finset.univ i (fun _ => π y),
      Finset.prod_ite_eq' Finset.univ j (fun _ => π y')]
    simp
  have hf : ∀ L : Fin M → Y, f (L i) (L j) =
      ∑ y, ∑ y', ((if L i = y then 1 else 0) * (if L j = y' then 1 else 0)) * f y y' := by
    intro L
    have : ∀ y, ∑ y', ((if L i = y then (1 : ℝ) else 0) * (if L j = y' then 1 else 0)) *
        f y y' = (if L i = y then f y (L j) else 0) := by
      intro y
      split_ifs with h
      · simp [Finset.sum_ite_eq]
      · simp
    rw [Finset.sum_congr rfl fun y _ => this y]
    simp
  calc ∑ L : Fin M → Y, listWt π L * f (L i) (L j)
      = ∑ L : Fin M → Y, ∑ y, ∑ y', (∏ k, ψ y y' k (L k)) * f y y' := by
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [hf L, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [hprod]; ring
    _ = ∑ y, ∑ y', (∑ L : Fin M → Y, ∏ k, ψ y y' k (L k)) * f y y' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_mul]
    _ = _ := by simp only [hfin]

/-- Random-coding average of the pair sum. -/
lemma sum_listWt_pairEnergy {n M : ℕ} (hM : 0 < M) (π : (Fin n → X) → ℝ) (hπ : ∑ y, π y = 1) :
    ∑ L : Fin M → Fin n → X, listWt π L * pairEnergy W L =
      ((M : ℝ) - 1) / 2 * ∑ y, ∑ y', π y * π y' * affProd W y y' := by
  unfold pairEnergy
  set Q := ∑ y, ∑ y', π y * π y' * affProd W y y'
  have : ∀ L : Fin M → Fin n → X, listWt π L * ((1 / (M : ℝ)) *
      ∑ i, ∑ j, if i < j then affProd W (L i) (L j) else 0) =
      (1 / (M : ℝ)) * ∑ i, ∑ j, if i < j then listWt π L * affProd W (L i) (L j) else 0 := by
    intro L
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp only [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ i : Fin M, ∑ L : Fin M → Fin n → X, ∑ j, (if i < j then listWt π L *
      affProd W (L i) (L j) else 0) = ∑ j, if i < j then Q else 0 := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact sum_listWt_pair π hπ (ne_of_lt h) (fun y y' => affProd W y y')
    · simp
  simp only [h2]
  have h3 : (∑ i : Fin M, ∑ j : Fin M, if i < j then Q else 0) =
      Q * (∑ i : Fin M, ∑ j : Fin M, if i < j then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h3, sum_pairs_one]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp

/-- Product distribution on words. -/
noncomputable def prodDist {n : ℕ} (P : X → ℝ) (w : Fin n → X) : ℝ := ∏ t, P (w t)

lemma sum_prodDist {n : ℕ} (P : X → ℝ) (hP : ∑ x, P x = 1) : ∑ w : Fin n → X, prodDist P w = 1 := by
  unfold prodDist
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => P x)]
  simp [hP]

/-- `∑_{w,w'} P^n(w) P^n(w') e^{-d(w,w')} = Q(P)^n`. -/
lemma sum_prodDist_affProd {n : ℕ} (P : X → ℝ) :
    ∑ y : Fin n → X, ∑ y' : Fin n → X, prodDist P y * prodDist P y' * affProd W y y' =
      (∑ x, ∑ x', P x * P x' * affinity W x x') ^ n := by
  have h1 : (∑ x, ∑ x', P x * P x' * affinity W x x') ^ n =
      ∏ _t : Fin n, ∑ x, ∑ x', P x * P x' * affinity W x x' := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1, Fintype.prod_sum (fun (_ : Fin n) (x : X) => ∑ x', P x * P x' * affinity W x x')]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum (fun (t : Fin n) (x' : X) => P (y t) * P x' * affinity W (y t) x')]
  refine Finset.sum_congr rfl fun y' _ => ?_
  unfold prodDist affProd
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- **Random coding** (Lemma 2(a), first step): `S^*(n, M) ≤ (M-1)/2 · Q(P)^n` for every
probability vector `P`. -/
theorem SStar_le_random {n M : ℕ} (hM : 0 < M) (P : X → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hP : ∑ x, P x = 1) :
    SStar W n M ≤ ((M : ℝ) - 1) / 2 * (∑ x, ∑ x', P x * P x' * affinity W x x') ^ n := by
  have hw0 : ∀ L : Fin M → Fin n → X, 0 ≤ listWt (prodDist P) L := fun L =>
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun t _ => hP0 _
  have hπ := sum_prodDist (n := n) P hP
  calc SStar W n M = ∑ L : Fin M → Fin n → X, listWt (prodDist P) L * SStar W n M := by
        rw [← Finset.sum_mul, sum_listWt _ hπ, one_mul]
    _ ≤ ∑ L : Fin M → Fin n → X, listWt (prodDist P) L * pairEnergy W L :=
        Finset.sum_le_sum fun L _ => mul_le_mul_of_nonneg_left (SStar_le_pairEnergy W L) (hw0 L)
    _ = _ := by rw [sum_listWt_pairEnergy W hM _ hπ, sum_prodDist_affProd]

/-- `Q(P) = ∑_{x,y} P_x P_y z_{xy} > 0` for a probability vector `P`. -/
lemma Q_pos (P : X → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hP : ∑ x, P x = 1) :
    0 < ∑ x, ∑ x', P x * P x' * affinity W x x' := by
  have hdiag : ∀ x, P x * P x ≤ ∑ x', P x * P x' * affinity W x x' := by
    intro x
    have := Finset.single_le_sum (f := fun x' => P x * P x' * affinity W x x')
      (fun x' _ => mul_nonneg (mul_nonneg (hP0 x) (hP0 x')) (affinity_nonneg W _ _))
      (Finset.mem_univ x)
    simpa [affinity_self] using this
  obtain ⟨x, hx⟩ : ∃ x, 0 < P x := by
    by_contra h; push Not at h
    have : ∑ x, P x ≤ 0 := Finset.sum_nonpos fun x _ => h x
    linarith
  calc (0 : ℝ) < P x * P x := mul_pos hx hx
    _ ≤ _ := hdiag x
    _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ x', P x * P x' * affinity W x x')
        (fun y _ => Finset.sum_nonneg fun x' _ =>
          mul_nonneg (mul_nonneg (hP0 y) (hP0 x')) (affinity_nonneg W _ _)) (Finset.mem_univ x)

end InfoTheory.PaperProofs.CqChannelLowRateReliability
