import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.Decoding
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.FourierEnergyExtra

/-! Remaining clauses of Theorem 1:
- Randomized (public-coin) simultaneous converse
- Matching public-coin sign-and-permutation achievability protocol
- Binary-KL inequalities, numerical floor at N = 2, and asymptotic 12x ratio. -/

open Finset Real InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-! ### Part 1: Public-coin randomized simultaneous lower bound -/

/-- Exact KL decomposition for a mixture over public randomness `R`:
`D((R, Y_P) ‖ (R, Y_Q)) = ∑ r, pR r * D(P_r ‖ Q_r)`. -/
theorem finiteDivergence_publicCoin {ρR α : Type*} [Fintype ρR] [Fintype α]
    (pR : ProbDist ρR) (P Q : ρR → α → ℝ) :
    finiteDivergence (fun z : ρR × α => pR.pmf z.1 * P z.1 z.2)
      (fun z : ρR × α => pR.pmf z.1 * Q z.1 z.2) =
      ∑ r : ρR, pR.pmf r * finiteDivergence (P r) (Q r) := by
  unfold finiteDivergence
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases hr : pR.pmf r = 0
  · simp [hr]
  · rw [mul_div_mul_left _ _ hr, mul_assoc]

set_option maxHeartbeats 800000 in
/-- Theorem 1 (Lower bound, randomized protocols): Any public-coin simultaneous
`b`-bit protocol achieving worst-case recovery probability `≥ 2/3` requires at
least `d_KL(2/3 ‖ 1/N) / (1 - 2η)^2 * (N / F_b(n, k))` parties. -/
theorem randomized_simultaneous_lower {n k b m : ℕ} {η : ℝ} {ρR : Type*} [Fintype ρR]
    (hb : 1 ≤ b) (hcount : 2 ≤ n.choose k) (hη : η ∈ Set.Ico (0 : ℝ) (1/2))
    (pR : ProbDist ρR) (M : ρR → Fin m → Example n → Fin (2^b))
    (decode : ρR × (Fin m → Fin (2^b)) → ↥(secrets n k))
    (hsucc : ∀ S : ↥(secrets n k),
      (∑ z : ρR × (Fin m → Fin (2^b)),
        if decode z = S then
          pR.pmf z.1 * ∏ j, messageMass (lpnMass S η) (M z.1 j) (z.2 j)
        else 0) ≥ (2/3 : ℝ)) :
    binaryDivergence (2/3) (1 / (n.choose k : ℝ)) / (1 - 2 * η) ^ 2 *
      ((n.choose k : ℝ) / F n k b) ≤ m := by
  classical
  have hprod_tot : ∀ (f : Fin m → Fin (2^b) → ℝ), (∀ j, ∑ y, f j y = 1) →
      (∑ y : Fin m → Fin (2^b), ∏ j, f j (y j)) = 1 := fun f hf => by
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]; simp [hf]
  let Qr (r : ρR) (y : Fin m → Fin (2^b)) : ℝ := ∏ j, messageMass (nullMass n) (M r j) (y j)
  let Pr (S : Finset (Fin n)) (r : ρR) (y : Fin m → Fin (2^b)) : ℝ :=
    ∏ j, messageMass (lpnMass S η) (M r j) (y j)
  let Q : ProbDist (ρR × (Fin m → Fin (2^b))) :=
    ⟨fun z => pR.pmf z.1 * Qr z.1 z.2,
     fun z => mul_nonneg (pR.nonneg z.1)
       (prod_nonneg fun j _ => messageMass_nonneg (nullMass_nonneg n) _ _),
     by
       rw [Fintype.sum_prod_type]
       have h1 (r : ρR) : ∑ y : Fin m → Fin (2^b), Qr r y = 1 :=
         hprod_tot _ (fun j => (messageMass_total _ _).trans (nullMass_total n))
       simp_rw [← mul_sum, h1, mul_one, pR.sum_one]⟩
  let P (S : ↥(secrets n k)) : ProbDist (ρR × (Fin m → Fin (2^b))) :=
    ⟨fun z => pR.pmf z.1 * Pr S.1 z.1 z.2,
     fun z => mul_nonneg (pR.nonneg z.1)
       (prod_nonneg fun j _ => messageMass_nonneg
         (lpnMass_nonneg S.1 ⟨hη.1, hη.2.le.trans (by norm_num)⟩) _ _),
     by
       rw [Fintype.sum_prod_type]
       have h1 (r : ρR) : ∑ y : Fin m → Fin (2^b), Pr S.1 r y = 1 :=
         hprod_tot _ (fun j => (messageMass_total _ _).trans (lpnMass_total S.1 η))
       simp_rw [← mul_sum, h1, mul_one, pR.sum_one]⟩
  have hac (S : ↥(secrets n k)) : AbsCont (P S) Q := by
    intro z hz
    change pR.pmf z.1 * Qr z.1 z.2 = 0 at hz
    change pR.pmf z.1 * Pr S.1 z.1 z.2 = 0
    rcases mul_eq_zero.mp hz with hr | hq
    · rw [hr, zero_mul]
    · obtain ⟨j, hj, h0⟩ := Finset.prod_eq_zero_iff.mp hq
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero hj
      rw [lpnMessage_eq_density, h0, zero_mul]
  have hcard : Fintype.card ↥(secrets n k) = n.choose k := by simp
  have hl := uniform_decoding_forward_lower (hcard.symm ▸ hcount) P Q hac decode hsucc
  rw [hcard] at hl
  have hu : ∑ S : ↥(secrets n k), finiteDivergence (P S).pmf Q.pmf ≤
      (1 - 2 * η) ^ 2 * (m : ℝ) * F n k b := by
    have hrew (S : ↥(secrets n k)) :
        finiteDivergence (P S).pmf Q.pmf =
          ∑ r : ρR, pR.pmf r * finiteDivergence (Pr S.1 r) (Qr r) :=
      finiteDivergence_publicCoin pR (Pr S.1) Qr
    simp_rw [hrew]
    rw [sum_comm]
    calc
      ∑ r : ρR, ∑ S : ↥(secrets n k), pR.pmf r * finiteDivergence (Pr S.1 r) (Qr r)
          = ∑ r : ρR, pR.pmf r * ∑ S ∈ secrets n k, finiteDivergence (Pr S r) (Qr r) := by
            apply sum_congr rfl; intro r _
            rw [← mul_sum]
            congr 1
            exact Finset.sum_coe_sort (secrets n k) (fun S => finiteDivergence (Pr S r) (Qr r))
      _ ≤ ∑ r : ρR, pR.pmf r * ((1 - 2 * η) ^ 2 * (m : ℝ) * F n k b) :=
            sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
              (simultaneous_forward_sum_le hη (M r)) (pR.nonneg r)
      _ = (1 - 2 * η) ^ 2 * (m : ℝ) * F n k b := by rw [← sum_mul, pR.sum_one, one_mul]
  have h := hl.trans hu
  have hk : k ≤ n := by by_contra! hlt; rw [Nat.choose_eq_zero_of_lt hlt] at hcount; omega
  have hF : 0 < F n k b := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hk hb)
  have hρ : 0 < 1 - 2 * η := by linarith [hη.2]
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos (pow_pos hρ 2) hF)]
  convert h using 1 <;> ring

/-! ### Part 2: Matching achievability upper bound (Theorem 1) -/

/-- A single party's public seed: random sign vector and coordinate permutation. -/
abbrev SingleSeed (n : ℕ) := (Fin n → Bool) × Equiv.Perm (Fin n)

private theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

/-- The bijective feature transformation `(x, y) ↦ (x̃, y)` where `x̃_{π(i)} = d_i x_i`. -/
def seedTransform {n : ℕ} (s : SingleSeed n) : Example n ≃ Example n where
  toFun z := (fun i => xor (s.1 (s.2.symm i)) (z.1 (s.2.symm i)), z.2)
  invFun z := (fun i => xor (s.1 i) (z.1 (s.2 i)), z.2)
  left_inv z := by
    ext i
    · simp only [Equiv.symm_apply_apply]
      cases s.1 i <;> cases z.1 i <;> rfl
    · rfl
  right_inv z := by
    ext i
    · simp only [Equiv.apply_symm_apply]
      cases s.1 (s.2.symm i) <;> cases z.1 i <;> rfl
    · rfl

private theorem labeledWalsh_seedTransform {n : ℕ} (s : SingleSeed n) (S : Finset (Fin n))
    (z : Example n) :
    labeledWalsh (S.map s.2.toEmbedding) (seedTransform s z) =
      walsh S s.1 * labeledWalsh S z := by
  unfold labeledWalsh walsh seedTransform
  simp only [Equiv.coe_fn_mk, Finset.prod_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
    sign_xor, Finset.prod_mul_distrib]
  ring

private theorem labeledWalsh_eq_seedTransform {n : ℕ} (s : SingleSeed n) (S : Finset (Fin n))
    (z : Example n) :
    labeledWalsh S z = walsh S s.1 * labeledWalsh (S.map s.2.toEmbedding) (seedTransform s z) := by
  rw [labeledWalsh_seedTransform, ← mul_assoc, ← sq, walsh_sq, one_mul]

/-- Average over all permutations `π : Perm (Fin n)` of a function of `S.map π` equals the
uniform average over `secrets n k`. -/
private theorem perm_avg_secrets {n k : ℕ} (S : Finset (Fin n)) (hS : S ∈ secrets n k)
    (g : Finset (Fin n) → ℝ) :
    (∑ pm : Equiv.Perm (Fin n), g (S.map pm.toEmbedding)) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (∑ T ∈ secrets n k, g T) / (n.choose k : ℝ) := by
  classical
  have hScard : S.card = k := (mem_powersetCard.mp hS).2
  have hmem (pm : Equiv.Perm (Fin n)) : S.map pm.toEmbedding ∈ secrets n k :=
    mem_powersetCard.mpr ⟨subset_univ _, by simp [hScard]⟩
  -- Every T ∈ secrets n k has the same number of permutations sending S to T
  have hfiber_eq (T : Finset (Fin n)) (hT : T ∈ secrets n k) :
      (univ.filter (fun pm : Equiv.Perm (Fin n) => S.map pm.toEmbedding = T)).card =
        (univ.filter (fun pm : Equiv.Perm (Fin n) => S.map pm.toEmbedding = S)).card := by
    have hTcard : T.card = S.card := by rw [(mem_powersetCard.mp hT).2, hScard]
    -- Construct a permutation σ mapping S to T
    have hcomp_card : (univ \ S).card = (univ \ T).card := by
      simp [Finset.card_sdiff, hTcard]
    let eST : ↥S ≃ ↥T := Fintype.equivOfCardEq (by simp [hTcard])
    let eComp : ↥(univ \ S) ≃ ↥(univ \ T) := Fintype.equivOfCardEq (by simp [hTcard])
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i => if h : i ∈ S then (eST ⟨i, h⟩).1
          else (eComp ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).1
        invFun := fun j => if h : j ∈ T then (eST.symm ⟨j, h⟩).1
          else (eComp.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).1
        left_inv := fun i => by
          by_cases h : i ∈ S
          · simp only [h, ↓reduceDIte]
            have hmemT : (eST ⟨i, h⟩).1 ∈ T := (eST ⟨i, h⟩).2
            rw [dif_pos hmemT]
            exact congrArg Subtype.val (eST.symm_apply_apply ⟨i, h⟩)
          · simp only [h, ↓reduceDIte]
            have hnotT : (eComp ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).1 ∉ T :=
              (mem_sdiff.mp (eComp ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).2).2
            rw [dif_neg hnotT]
            exact congrArg Subtype.val (eComp.symm_apply_apply ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩)
        right_inv := fun j => by
          by_cases h : j ∈ T
          · simp only [h, ↓reduceDIte]
            have hmemS : (eST.symm ⟨j, h⟩).1 ∈ S := (eST.symm ⟨j, h⟩).2
            rw [dif_pos hmemS]
            exact congrArg Subtype.val (eST.apply_symm_apply ⟨j, h⟩)
          · simp only [h, ↓reduceDIte]
            have hnotS : (eComp.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).1 ∉ S :=
              (mem_sdiff.mp (eComp.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).2).2
            rw [dif_neg hnotS]
            exact congrArg Subtype.val (eComp.apply_symm_apply ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩) }
    have hσS : S.map σ.toEmbedding = T := by
      ext j
      simp only [mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨i, hi, rfl⟩
        change (if h : i ∈ S then (eST ⟨i, h⟩).1 else _) ∈ T
        rw [dif_pos hi]
        exact (eST ⟨i, hi⟩).2
      · intro hj
        refine ⟨(eST.symm ⟨j, hj⟩).1, (eST.symm ⟨j, hj⟩).2, ?_⟩
        change (if h : (eST.symm ⟨j, hj⟩).1 ∈ S then (eST ⟨(eST.symm ⟨j, hj⟩).1, h⟩).1 else _) = j
        rw [dif_pos (eST.symm ⟨j, hj⟩).2]
        exact congrArg Subtype.val (eST.apply_symm_apply ⟨j, hj⟩)
    refine Finset.card_bij (fun pm _ => σ.symm * pm) ?_ ?_ ?_
    · intro pm hpm
      simp only [mem_filter, mem_univ, true_and] at hpm ⊢
      have hcomp : S.map (σ.symm * pm).toEmbedding = (S.map pm.toEmbedding).map σ.symm.toEmbedding := by
        ext x
        simp only [mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨pm a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      rw [hcomp, hpm, ← hσS]
      ext x
      simp only [mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
      · intro hx; exact ⟨σ x, ⟨x, hx, rfl⟩, by simp⟩
    · intro pm₁ _ pm₂ _ h; exact mul_left_cancel h
    · intro pm hpm
      simp only [mem_filter, mem_univ, true_and] at hpm ⊢
      refine ⟨σ * pm, ?_, by ext x; simp [Equiv.Perm.mul_apply]⟩
      have hcomp : S.map (σ * pm).toEmbedding = (S.map pm.toEmbedding).map σ.toEmbedding := by
        ext x
        simp only [mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨pm a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      rw [hcomp, hpm, hσS]
  let c := (univ.filter (fun pm : Equiv.Perm (Fin n) => S.map pm.toEmbedding = S)).card
  have hsum : ∑ pm : Equiv.Perm (Fin n), g (S.map pm.toEmbedding) =
      (c : ℝ) * ∑ T ∈ secrets n k, g T := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun pm : Equiv.Perm (Fin n) => S.map pm.toEmbedding)
      (fun pm _ => hmem pm)]
    rw [mul_sum]
    apply sum_congr rfl
    intro T hT
    have hconst : ∑ pm ∈ univ.filter (fun pm : Equiv.Perm (Fin n) => S.map pm.toEmbedding = T),
        g (S.map pm.toEmbedding) =
        ∑ _pm ∈ univ.filter (fun pm : Equiv.Perm (Fin n) => S.map pm.toEmbedding = T), g T :=
      sum_congr rfl fun pm hpm => by rw [(mem_filter.mp hpm).2]
    rw [hconst, sum_const, nsmul_eq_mul, hfiber_eq T hT]
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (c : ℝ) * (n.choose k : ℝ) := by
    have hconst1 : ∑ _pm : Equiv.Perm (Fin n), (1 : ℝ) = (c : ℝ) * ∑ _T ∈ secrets n k, (1 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun pm : Equiv.Perm (Fin n) => S.map pm.toEmbedding)
        (fun pm _ => hmem pm)]
      rw [mul_sum]
      apply sum_congr rfl
      intro T hT
      rw [sum_const, nsmul_eq_mul, hfiber_eq T hT, mul_one]
    simpa [secrets_card] using hconst1
  have hc_pos : (c : ℝ) ≠ 0 := by
    have h1 : (1 : Equiv.Perm (Fin n)) ∈ univ.filter (fun pm : Equiv.Perm (Fin n) => S.map pm.toEmbedding = S) := by
      simp only [mem_filter, mem_univ, true_and]
      ext x
      simp only [mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]
    have : 0 < c := Finset.card_pos.mpr ⟨1, h1⟩
    exact Nat.cast_ne_zero.mpr this.ne'
  rw [hsum, hcard_perm]
  rw [mul_div_mul_left _ _ hc_pos]

set_option maxHeartbeats 800000 in
/-- Theorem 1 (Matching achievability upper bound): For any `n, k, b, η` with `2 ≤ n.choose k`,
`1 ≤ b`, `η ∈ [0, 1/2)`, and any `m ≥ 8 * log (3 * (N - 1)) / (1 - 2η)^2 * (N / F_b(n, k))`,
there exists a public-coin simultaneous `b`-bit protocol achieving worst-case recovery
probability `≥ 2/3` over all `k`-sparse parities. -/
theorem simultaneous_achievability {n k b m : ℕ} {η : ℝ}
    (hb : 1 ≤ b) (hcount : 2 ≤ n.choose k) (hη : η ∈ Set.Ico (0 : ℝ) (1/2))
    (hm : 8 * log (3 * ((n.choose k : ℝ) - 1)) / (1 - 2 * η) ^ 2 *
      ((n.choose k : ℝ) / F n k b) ≤ m) :
    ∃ (ρR : Type) (_ : Fintype ρR) (pR : ProbDist ρR)
      (M : ρR → Fin m → Example n → Fin (2^b))
      (decode : ρR × (Fin m → Fin (2^b)) → ↥(secrets n k)),
      ∀ S : ↥(secrets n k),
        (∑ z : ρR × (Fin m → Fin (2^b)),
          if decode z = S then
            pR.pmf z.1 * ∏ j, messageMass (lpnMass S η) (M z.1 j) (z.2 j)
          else 0) ≥ (2/3 : ℝ) := by
  classical
  obtain ⟨Mstar, hMstar⟩ := F_attained n k b
  let ρ : ℝ := 1 - 2 * η
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [hη.2]
  have hρ1 : ρ ≤ 1 := by dsimp [ρ]; linarith [hη.1]
  let N : ℝ := n.choose k
  have hN2 : 2 ≤ N := by dsimp [N]; exact_mod_cast hcount
  have hNpos : 0 < N := by linarith
  have hk : k ≤ n := by by_contra! hlt; rw [Nat.choose_eq_zero_of_lt hlt] at hcount; omega
  have hFpos : 0 < F n k b := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hk hb)
  -- Single-party components
  let q0 : Fin (2^b) → ℝ := messageMass (nullMass n) Mstar
  let u (T : Finset (Fin n)) (a : Fin (2^b)) : ℝ :=
    messageMean (nullMass n) (labeledWalsh T) Mstar a
  let pDens (S : Finset (Fin n)) (s : SingleSeed n) (a : Fin (2^b)) : ℝ :=
    1 + ρ * walsh S s.1 * u (S.map s.2.toEmbedding) a
  have hpDens_bounds (S : Finset (Fin n)) (s : SingleSeed n) (a : Fin (2^b)) :
      pDens S s a ∈ Set.Icc (0 : ℝ) 2 := by
    have hu := lpnMessage_bias_bounds (S.map s.2.toEmbedding) Mstar a
    have hw : walsh S s.1 = 1 ∨ walsh S s.1 = -1 := by
      have := sq_eq_sq_iff_eq_or_eq_neg.mp ((walsh_sq S s.1).trans (by norm_num : (1 : ℝ) = 1^2))
      exact this
    dsimp [pDens]
    rcases hw with hw | hw <;> rw [hw] <;> constructor <;> nlinarith [hu.1, hu.2]
  let Msingle (s : SingleSeed n) (z : Example n) : Fin (2^b) := Mstar (seedTransform s z)
  have hq_single (s : SingleSeed n) (a : Fin (2^b)) :
      messageMass (nullMass n) (Msingle s) a = q0 a := by
    dsimp [Msingle, q0]
    unfold messageMass
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv (seedTransform s) _ _ (fun _ => rfl)
  have hp_single (S : Finset (Fin n)) (s : SingleSeed n) (a : Fin (2^b)) :
      messageMass (lpnMass S η) (Msingle s) a = q0 a * pDens S s a := by
    rw [lpnMessage_eq_density, hq_single]
    have hmean : messageMoment (nullMass n) (labeledWalsh S) (Msingle s) a =
        walsh S s.1 * messageMoment (nullMass n) (labeledWalsh (S.map s.2.toEmbedding)) Mstar a := by
      dsimp [Msingle]
      unfold messageMoment messageMass
      rw [Finset.sum_filter, Finset.sum_filter, mul_sum]
      refine Fintype.sum_equiv (seedTransform s) _ _ (fun z => ?_)
      simp only [labeledWalsh_eq_seedTransform s S z, nullMass]
      split <;> ring
    have hmean_eq : messageMean (nullMass n) (labeledWalsh S) (Msingle s) a =
        walsh S s.1 * u (S.map s.2.toEmbedding) a := by
      dsimp [u]
      unfold messageMean
      rw [hmean, hq_single, mul_div_assoc]
    rw [hmean_eq]
    dsimp [pDens, ρ]
    ring
  -- Single-party null law ν₀ on SingleSeed n × Fin (2^b)
  let cardSeed : ℝ := Fintype.card (SingleSeed n)
  have hcardSeed_pos : 0 < cardSeed := by
    dsimp [cardSeed]
    exact_mod_cast Fintype.card_pos (α := SingleSeed n)
  let ν0 (s : SingleSeed n) (a : Fin (2^b)) : ℝ := (1 / cardSeed) * q0 a
  have hν0_nonneg (s : SingleSeed n) (a : Fin (2^b)) : 0 ≤ ν0 s a :=
    mul_nonneg (by positivity) (messageMass_nonneg (nullMass_nonneg n) Mstar a)
  have hν0_sum : ∑ s : SingleSeed n, ∑ a : Fin (2^b), ν0 s a = 1 := by
    have hq0_tot : ∑ a : Fin (2^b), q0 a = 1 := (messageMass_total _ _).trans (nullMass_total n)
    have hterm : ∀ _s : SingleSeed n, ∑ a : Fin (2^b), ν0 _s a = 1 / cardSeed := fun _ => by
      dsimp [ν0]; rw [← mul_sum, hq0_tot, mul_one]
    simp_rw [hterm]
    rw [sum_const, card_univ, nsmul_eq_mul]
    change cardSeed * (1 / cardSeed) = 1
    field_simp [hcardSeed_pos.ne']
  have hpDens_mean (S : Finset (Fin n)) :
      ∑ s : SingleSeed n, ∑ a : Fin (2^b), ν0 s a * pDens S s a = 1 := by
    have h1 (s : SingleSeed n) : ∑ a : Fin (2^b), q0 a * pDens S s a = 1 := by
      simp_rw [← hp_single S s]
      exact (messageMass_total _ _).trans (lpnMass_total S η)
    have hterm (s : SingleSeed n) : ∑ a : Fin (2^b), ν0 s a * pDens S s a = 1 / cardSeed := by
      dsimp [ν0]; simp_rw [mul_assoc]; rw [← mul_sum, h1 s, mul_one]
    simp_rw [hterm]
    rw [sum_const, card_univ, nsmul_eq_mul]
    change cardSeed * (1 / cardSeed) = 1
    field_simp [hcardSeed_pos.ne']
  -- Single-party Hellinger affinity bound for S ≠ S'
  have hHellinger (S S' : Finset (Fin n)) (hS : S ∈ secrets n k) (hS' : S' ∈ secrets n k)
      (hne : S ≠ S') :
      ∑ s : SingleSeed n, ∑ a : Fin (2^b), ν0 s a * Real.sqrt (pDens S s a * pDens S' s a) ≤
        Real.exp (-ρ ^ 2 * F n k b / (8 * N)) := by
    -- First compute E_{ν₀}[(p_S - p_{S'})²] = 2 ρ² F / N
    have hL2 : ∑ s : SingleSeed n, ∑ a : Fin (2^b), ν0 s a * (pDens S s a - pDens S' s a) ^ 2 =
        2 * ρ ^ 2 * F n k b / N := by
      have hexp (s : SingleSeed n) (a : Fin (2^b)) :
          (pDens S s a - pDens S' s a) ^ 2 =
            ρ ^ 2 * u (S.map s.2.toEmbedding) a ^ 2 +
            ρ ^ 2 * u (S'.map s.2.toEmbedding) a ^ 2 -
            2 * ρ ^ 2 * (walsh S s.1 * walsh S' s.1) *
              (u (S.map s.2.toEmbedding) a * u (S'.map s.2.toEmbedding) a) := by
        dsimp [pDens]
        have h1 := walsh_sq S s.1
        have h2 := walsh_sq S' s.1
        calc
          (1 + ρ * walsh S s.1 * u (S.map s.2.toEmbedding) a -
              (1 + ρ * walsh S' s.1 * u (S'.map s.2.toEmbedding) a)) ^ 2
              = ρ ^ 2 * walsh S s.1 ^ 2 * u (S.map s.2.toEmbedding) a ^ 2 +
                ρ ^ 2 * walsh S' s.1 ^ 2 * u (S'.map s.2.toEmbedding) a ^ 2 -
                2 * ρ ^ 2 * (walsh S s.1 * walsh S' s.1) *
                  (u (S.map s.2.toEmbedding) a * u (S'.map s.2.toEmbedding) a) := by ring
          _ = _ := by rw [h1, h2]; ring
      simp_rw [hexp, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
      have hterm_single (T : Finset (Fin n)) (hT : T ∈ secrets n k) :
          ∑ s : SingleSeed n, ∑ a : Fin (2^b),
              ν0 s a * (ρ ^ 2 * u (T.map s.2.toEmbedding) a ^ 2) =
            ρ ^ 2 * F n k b / N := by
        rw [Fintype.sum_prod_type]
        have hinner (pm : Equiv.Perm (Fin n)) :
            ∑ a : Fin (2^b), q0 a * (ρ ^ 2 * u (T.map pm.toEmbedding) a ^ 2) =
              ρ ^ 2 * messageEnergy (nullMass n) (labeledWalsh (T.map pm.toEmbedding)) Mstar := by
          unfold messageEnergy
          rw [mul_sum]
          apply sum_congr rfl; intro a _; dsimp [q0, u]; ring
        simp_rw [ν0, mul_assoc, ← mul_sum, hinner, sum_const, card_univ, nsmul_eq_mul]
        rw [← mul_sum]
        have hcard_split : cardSeed = (2 : ℝ) ^ n * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
          dsimp [cardSeed]
          rw [Fintype.card_prod]
          simp [Fintype.card_fun]
        have hperm := perm_avg_secrets T hT
          (fun U => messageEnergy (nullMass n) (labeledWalsh U) Mstar)
        have hcardD : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
        rw [hcardD, hcard_split]
        have hF_eq : ∑ U ∈ secrets n k, messageEnergy (nullMass n) (labeledWalsh U) Mstar =
            F n k b := hMstar
        rw [hF_eq] at hperm
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        have hperm_pos : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin n))).ne'
        calc
          1 / ((2 : ℝ) ^ n * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
              ((2 : ℝ) ^ n * (ρ ^ 2 * ∑ pm : Equiv.Perm (Fin n),
                messageEnergy (nullMass n) (labeledWalsh (T.map pm.toEmbedding)) Mstar))
              = ρ ^ 2 * ((∑ pm : Equiv.Perm (Fin n),
                  messageEnergy (nullMass n) (labeledWalsh (T.map pm.toEmbedding)) Mstar) /
                  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by field_simp [h2n, hperm_pos]
          _ = ρ ^ 2 * (F n k b / N) := by rw [hperm]
          _ = ρ ^ 2 * F n k b / N := by ring
      have hcross :
          ∑ s : SingleSeed n, ∑ a : Fin (2^b),
              ν0 s a * (2 * ρ ^ 2 * (walsh S s.1 * walsh S' s.1) *
                (u (S.map s.2.toEmbedding) a * u (S'.map s.2.toEmbedding) a)) = 0 := by
        rw [Fintype.sum_prod_type_right]
        apply Finset.sum_eq_zero
        intro pm _
        have hfactor :
            ∑ d : Fin n → Bool, ∑ a : Fin (2^b),
                ν0 (d, pm) a * (2 * ρ ^ 2 * (walsh S d * walsh S' d) *
                  (u (S.map pm.toEmbedding) a * u (S'.map pm.toEmbedding) a)) =
              (∑ d : Fin n → Bool, walsh (symmDiff S S') d) *
                (∑ a : Fin (2^b), (1 / cardSeed) * q0 a * (2 * ρ ^ 2 *
                  (u (S.map pm.toEmbedding) a * u (S'.map pm.toEmbedding) a))) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro d _
          rw [mul_sum]
          apply sum_congr rfl
          intro a _
          rw [← walsh_mul S S' d]
          dsimp [ν0]; ring
        rw [hfactor, walsh_sum_eq]
        have hsd : symmDiff S S' ≠ ∅ := fun h => hne (symmDiff_eq_bot.mp h)
        simp [hsd]
      rw [hterm_single S hS, hterm_single S' hS', hcross]
      ring
    -- Pointwise: (p_S - p_{S'})² ≤ 8 (√p_S - √p_{S'})²
    have hpt (s : SingleSeed n) (a : Fin (2^b)) :
        (pDens S s a - pDens S' s a) ^ 2 ≤
          8 * (Real.sqrt (pDens S s a) - Real.sqrt (pDens S' s a)) ^ 2 := by
      have h1 := hpDens_bounds S s a
      have h2 := hpDens_bounds S' s a
      have hdiff : pDens S s a - pDens S' s a =
          (Real.sqrt (pDens S s a) - Real.sqrt (pDens S' s a)) *
            (Real.sqrt (pDens S s a) + Real.sqrt (pDens S' s a)) := by
        have hs1 := Real.sq_sqrt h1.1
        have hs2 := Real.sq_sqrt h2.1
        nlinarith [hs1, hs2]
      have hsum_le : Real.sqrt (pDens S s a) + Real.sqrt (pDens S' s a) ≤ 2 * Real.sqrt 2 := by
        linarith [Real.sqrt_le_sqrt h1.2, Real.sqrt_le_sqrt h2.2]
      have hsum_nn : 0 ≤ Real.sqrt (pDens S s a) + Real.sqrt (pDens S' s a) := by positivity
      have hsum_sq : (Real.sqrt (pDens S s a) + Real.sqrt (pDens S' s a)) ^ 2 ≤ 8 := by
        have hsq := mul_self_le_mul_self hsum_nn hsum_le
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [hsq, hs2]
      rw [hdiff, mul_pow]
      nlinarith [sq_nonneg (Real.sqrt (pDens S s a) - Real.sqrt (pDens S' s a))]
    have hH2 : ∑ s : SingleSeed n, ∑ a : Fin (2^b),
        ν0 s a * (Real.sqrt (pDens S s a) - Real.sqrt (pDens S' s a)) ^ 2 =
        2 - 2 * ∑ s : SingleSeed n, ∑ a : Fin (2^b),
          ν0 s a * Real.sqrt (pDens S s a * pDens S' s a) := by
      have hexp (s : SingleSeed n) (a : Fin (2^b)) :
          (Real.sqrt (pDens S s a) - Real.sqrt (pDens S' s a)) ^ 2 =
            pDens S s a + pDens S' s a - 2 * Real.sqrt (pDens S s a * pDens S' s a) := by
        have h1 := (hpDens_bounds S s a).1
        have h2 := (hpDens_bounds S' s a).1
        rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sqrt_mul h1]
        ring
      simp_rw [hexp, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
        hpDens_mean S, hpDens_mean S',
        show ∀ s a, ν0 s a * (2 * Real.sqrt (pDens S s a * pDens S' s a)) =
          2 * (ν0 s a * Real.sqrt (pDens S s a * pDens S' s a)) by intros; ring,
        ← mul_sum]
      ring
    have hineq : 2 * ρ ^ 2 * F n k b / N ≤
        8 * (2 - 2 * ∑ s : SingleSeed n, ∑ a : Fin (2^b),
          ν0 s a * Real.sqrt (pDens S s a * pDens S' s a)) := by
      rw [← hL2, ← hH2, mul_sum]
      refine sum_le_sum fun s _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      have := mul_le_mul_of_nonneg_left (hpt s a) (hν0_nonneg s a)
      linarith
    have haff_le : ∑ s : SingleSeed n, ∑ a : Fin (2^b),
        ν0 s a * Real.sqrt (pDens S s a * pDens S' s a) ≤
        1 - ρ ^ 2 * F n k b / (8 * N) := by
      have hdiv16 : 2 * ρ ^ 2 * F n k b / N = 16 * (ρ ^ 2 * F n k b / (8 * N)) := by ring
      linarith [hineq, hdiv16]
    calc
      _ ≤ 1 - ρ ^ 2 * F n k b / (8 * N) := haff_le
      _ ≤ Real.exp (-ρ ^ 2 * F n k b / (8 * N)) := by
        have h := Real.add_one_le_exp (-ρ ^ 2 * F n k b / (8 * N))
        have hneg : -ρ ^ 2 * F n k b / (8 * N) = -(ρ ^ 2 * F n k b / (8 * N)) := by ring
        linarith
  -- Now construct the m-party protocol
  let ρR := Fin m → SingleSeed n
  let pR : ProbDist ρR :=
    ⟨fun _ => 1 / (Fintype.card ρR : ℝ),
     fun _ => by positivity,
     by
       simp only [sum_const, card_univ, nsmul_eq_mul]
       have hpos : (Fintype.card ρR : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := ρR)).ne'
       field_simp [hpos]⟩
  let M : ρR → Fin m → Example n → Fin (2^b) := fun r j z => Msingle (r j) z
  let L (T : Finset (Fin n)) (z : ρR × (Fin m → Fin (2^b))) : ℝ :=
    ∏ j : Fin m, pDens T (z.1 j) (z.2 j)
  have hL_nonneg (T : Finset (Fin n)) (z : ρR × (Fin m → Fin (2^b))) : 0 ≤ L T z :=
    prod_nonneg fun j _ => (hpDens_bounds T (z.1 j) (z.2 j)).1
  have hS_ne : (univ : Finset ↥(secrets n k)).Nonempty := by
    obtain ⟨S0, hS0⟩ := secrets_nonempty hk
    exact ⟨⟨S0, hS0⟩, mem_univ _⟩
  have hex_decode : ∃ decode : ρR × (Fin m → Fin (2^b)) → ↥(secrets n k),
      ∀ z (T : ↥(secrets n k)), L T.1 z ≤ L (decode z).1 z := by
    refine ⟨fun z => Classical.choose (Finset.exists_max_image (univ : Finset ↥(secrets n k))
      (fun T => L T.1 z) hS_ne), fun z T => ?_⟩
    exact (Classical.choose_spec (Finset.exists_max_image (univ : Finset ↥(secrets n k))
      (fun T => L T.1 z) hS_ne)).2 T (mem_univ T)
  obtain ⟨decode, hdecode_max⟩ := hex_decode
  refine ⟨ρR, inferInstance, pR, M, decode, ?_⟩
  intro S
  -- Rewrite total probability under P_S
  let PS (z : ρR × (Fin m → Fin (2^b))) : ℝ :=
    pR.pmf z.1 * ∏ j : Fin m, messageMass (lpnMass S η) (M z.1 j) (z.2 j)
  have hPS_eq (z : ρR × (Fin m → Fin (2^b))) :
      PS z = (∏ j : Fin m, ν0 (z.1 j) (z.2 j)) * L S.1 z := by
    dsimp [PS, M, L, pR, ν0]
    simp_rw [hp_single]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hcard_rho : (Fintype.card ρR : ℝ) = cardSeed ^ m := by
      dsimp [ρR, cardSeed]; simp [Fintype.card_fun]
    rw [hcard_rho, one_div_pow, mul_assoc]
  have hPS_sum : ∑ z : ρR × (Fin m → Fin (2^b)), PS z = 1 := by
    rw [Fintype.sum_prod_type]
    have htot (r : ρR) :
        ∑ y : Fin m → Fin (2^b), ∏ j : Fin m, messageMass (lpnMass S.1 η) (M r j) (y j) = 1 := by
      rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
      have h1 (j : Fin m) : ∑ a : Fin (2^b), messageMass (lpnMass S.1 η) (M r j) a = 1 :=
        (messageMass_total _ _).trans (lpnMass_total S.1 η)
      simp_rw [h1, Finset.prod_const_one]
    simp_rw [PS, ← mul_sum, htot, mul_one, pR.sum_one]
  -- Bound error probability Pr_{P_S}(decode ≠ S) ≤ 1/3
  have herr_le : (∑ z : ρR × (Fin m → Fin (2^b)), if decode z ≠ S then PS z else 0) ≤ 1 / 3 := by
    have hpoint (z : ρR × (Fin m → Fin (2^b))) :
        (if decode z ≠ S then PS z else 0) ≤
          ∑ S' ∈ (secrets n k).erase S.1,
            (∏ j : Fin m, ν0 (z.1 j) (z.2 j)) * Real.sqrt (L S.1 z * L S' z) := by
      by_cases hdec : decode z = S
      · simp only [hdec, ne_eq, not_true_eq_false, ↓reduceIte]
        exact sum_nonneg fun S' _ => mul_nonneg (prod_nonneg fun j _ => hν0_nonneg (z.1 j) (z.2 j)) (Real.sqrt_nonneg _)
      · simp only [hdec, ne_eq, not_false_eq_true, ↓reduceIte, hPS_eq]
        have hmem : (decode z).1 ∈ (secrets n k).erase S.1 :=
          mem_erase.mpr ⟨fun heq => hdec (Subtype.ext heq), (decode z).2⟩
        have hle : L S.1 z ≤ Real.sqrt (L S.1 z * L (decode z).1 z) := by
          have hmax := hdecode_max z S
          have hnn := hL_nonneg S.1 z
          calc
            L S.1 z = Real.sqrt (L S.1 z * L S.1 z) := (Real.sqrt_mul_self hnn).symm
            _ ≤ Real.sqrt (L S.1 z * L (decode z).1 z) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmax hnn)
        calc
          (∏ j, ν0 (z.1 j) (z.2 j)) * L S.1 z
              ≤ (∏ j, ν0 (z.1 j) (z.2 j)) * Real.sqrt (L S.1 z * L (decode z).1 z) :=
            mul_le_mul_of_nonneg_left hle (prod_nonneg fun j _ => hν0_nonneg (z.1 j) (z.2 j))
          _ ≤ ∑ S' ∈ (secrets n k).erase S.1,
                (∏ j, ν0 (z.1 j) (z.2 j)) * Real.sqrt (L S.1 z * L S' z) :=
            single_le_sum (f := fun S' => (∏ j, ν0 (z.1 j) (z.2 j)) * Real.sqrt (L S.1 z * L S' z))
              (fun S' _ => mul_nonneg (prod_nonneg fun j _ => hν0_nonneg (z.1 j) (z.2 j))
                (Real.sqrt_nonneg _)) hmem
    have hprod_hell (S' : Finset (Fin n)) (hS' : S' ∈ (secrets n k).erase S.1) :
        ∑ z : ρR × (Fin m → Fin (2^b)),
          (∏ j : Fin m, ν0 (z.1 j) (z.2 j)) * Real.sqrt (L S.1 z * L S' z) ≤
          Real.exp (- (m : ℝ) * ρ ^ 2 * F n k b / (8 * N)) := by
      -- Factor over j : Fin m
      have hfac (z : ρR × (Fin m → Fin (2^b))) :
          (∏ j : Fin m, ν0 (z.1 j) (z.2 j)) * Real.sqrt (L S.1 z * L S' z) =
            ∏ j : Fin m, ν0 (z.1 j) (z.2 j) *
              Real.sqrt (pDens S.1 (z.1 j) (z.2 j) * pDens S' (z.1 j) (z.2 j)) := by
        have hmul : L S.1 z * L S' z =
            ∏ j : Fin m, (pDens S.1 (z.1 j) (z.2 j) * pDens S' (z.1 j) (z.2 j)) := by
          dsimp [L]; exact (Finset.prod_mul_distrib).symm
        rw [hmul, Real.sqrt_prod _ (fun j _ => mul_nonneg (hpDens_bounds S.1 (z.1 j) (z.2 j)).1
          (hpDens_bounds S' (z.1 j) (z.2 j)).1), ← Finset.prod_mul_distrib]
      simp_rw [hfac]
      -- Equiv (Fin m → SingleSeed n) × (Fin m → Fin (2^b)) ≃ (Fin m → SingleSeed n × Fin (2^b))
      let e : (ρR × (Fin m → Fin (2^b))) ≃ (Fin m → SingleSeed n × Fin (2^b)) :=
        { toFun := fun z j => (z.1 j, z.2 j)
          invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let g : SingleSeed n × Fin (2^b) → ℝ :=
        fun p => ν0 p.1 p.2 * Real.sqrt (pDens S.1 p.1 p.2 * pDens S' p.1 p.2)
      have hsum_e :
          (∑ z : ρR × (Fin m → Fin (2^b)), ∏ j : Fin m,
            ν0 (z.1 j) (z.2 j) * Real.sqrt (pDens S.1 (z.1 j) (z.2 j) * pDens S' (z.1 j) (z.2 j))) =
          ∑ f : Fin m → SingleSeed n × Fin (2^b), ∏ j : Fin m, g (f j) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hsum_e]
      rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset (g := fun (_ : Fin m) => g),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp [g]
      rw [Fintype.sum_prod_type]
      have hH := hHellinger S.1 S' S.2 (mem_of_mem_erase hS') (ne_of_mem_erase hS').symm
      have hnn : 0 ≤ ∑ s : SingleSeed n, ∑ a : Fin (2^b),
          ν0 s a * Real.sqrt (pDens S.1 s a * pDens S' s a) :=
        sum_nonneg fun s _ => sum_nonneg fun a _ => mul_nonneg (hν0_nonneg s a) (Real.sqrt_nonneg _)
      calc
        _ ≤ (Real.exp (-ρ ^ 2 * F n k b / (8 * N))) ^ m := pow_le_pow_left₀ hnn hH m
        _ = Real.exp (-(m : ℝ) * ρ ^ 2 * F n k b / (8 * N)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    calc
      (∑ z, if decode z ≠ S then PS z else 0)
          ≤ ∑ z, ∑ S' ∈ (secrets n k).erase S.1,
              (∏ j, ν0 (z.1 j) (z.2 j)) * Real.sqrt (L S.1 z * L S' z) :=
        sum_le_sum fun z _ => hpoint z
      _ = ∑ S' ∈ (secrets n k).erase S.1, ∑ z,
            (∏ j, ν0 (z.1 j) (z.2 j)) * Real.sqrt (L S.1 z * L S' z) := sum_comm
      _ ≤ ∑ _S' ∈ (secrets n k).erase S.1,
            Real.exp (-(m : ℝ) * ρ ^ 2 * F n k b / (8 * N)) :=
        sum_le_sum fun S' hS' => hprod_hell S' hS'
      _ = (N - 1) * Real.exp (-(m : ℝ) * ρ ^ 2 * F n k b / (8 * N)) := by
        rw [sum_const, Finset.card_erase_of_mem S.2, secrets_card, nsmul_eq_mul]
        have h1 : 1 ≤ n.choose k := by omega
        rw [Nat.cast_sub h1, Nat.cast_one]
      _ ≤ 1 / 3 := by
        have hN1_pos : 0 < N - 1 := by linarith
        have hexp_arg : -log (3 * (N - 1)) ≥ -(m : ℝ) * ρ ^ 2 * F n k b / (8 * N) := by
          have hm' : 8 * log (3 * (N - 1)) * N ≤ (m : ℝ) * (ρ ^ 2 * F n k b) := by
            have h1 := hm
            rw [div_mul_div_comm, div_le_iff₀ (mul_pos (pow_pos hρ 2) hFpos)] at h1
            linarith
          have hdiv : log (3 * (N - 1)) ≤ (m : ℝ) * ρ ^ 2 * F n k b / (8 * N) := by
            rw [le_div_iff₀ (by positivity : 0 < 8 * N)]
            linarith
          have hneg : -(m : ℝ) * ρ ^ 2 * F n k b / (8 * N) = -((m : ℝ) * ρ ^ 2 * F n k b / (8 * N)) := by ring
          linarith
        calc
          (N - 1) * Real.exp (-(m : ℝ) * ρ ^ 2 * F n k b / (8 * N))
              ≤ (N - 1) * Real.exp (-log (3 * (N - 1))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hN1_pos.le
          _ = (N - 1) * (3 * (N - 1))⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = 1 / 3 := by field_simp [hN1_pos.ne']
  have hcomp : (∑ z, if decode z = S then PS z else 0) +
      (∑ z, if decode z ≠ S then PS z else 0) = 1 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ z, PS z := sum_congr rfl fun z _ => by by_cases h : decode z = S <;> simp [h]
      _ = 1 := hPS_sum
  linarith

/-! ### Part 3: Binary-KL inequalities and asymptotic 12x ratio (Theorem 1) -/

/-- For every `N ≥ 2`, `d_KL(2/3 ‖ 1/N) > (2/3) ln N - ln 2`. -/
theorem forwardGuessing_gt {N : ℝ} (hN : 2 ≤ N) :
    (2 / 3 : ℝ) * log N - log 2 < binaryDivergence (2 / 3) (1 / N) := by
  rw [forwardGuessing_identity hN]
  have hNpos : 0 < N := by linarith
  have hNm1 : 0 < N - 1 := by linarith
  have hlog_lt : log (N - 1) < log N := Real.log_lt_log hNm1 (by linarith)
  have hhe_lt : binaryEntropyNats (1 / 3) < log 2 := by
    unfold binaryEntropyNats
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      Real.log_div one_ne_zero (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    -- Need: log 3 - (2/3) log 2 < log 2, i.e., log 3 < (5/3) log 2, i.e., 3^3 = 27 < 32 = 2^5
    have h27 : log (27 : ℝ) < log (32 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : log (27 : ℝ) = 3 * log 3 := by
      rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h2 : log (32 : ℝ) = 5 * log 2 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  linarith

/-- Numerical floor at `N = 2`: `d_KL(2/3 ‖ 1/2) > 0.0566`. -/
theorem forwardGuessing_two_gt : (0.0566 : ℝ) < binaryDivergence (2 / 3) (1 / 2) := by
  rw [forwardGuessing_two]
  -- (5/3) log 2 - log 3 > 0.0566 ↔ (1/3) log (32/27) > 0.0566 ↔ log (32/27) > 0.1698
  -- Since log(1 + x) > x - x^2/2 for x > 0 (or exp(0.1698) < 32/27):
  -- Actually 32/27 = 1 + 5/27, and 1 - (27/32) = 5/32 = 0.15625 (too small),
  -- use log(32/27) = -log(1 - 5/32) > 5/32 + (5/32)^2/2 = 0.15625 + 0.012207 = 0.16845 (close)
  -- Better: log((1+u)/(1-u)) > 2u + 2u^3/3 with u = 5/59: 2*(5/59) = 10/59 = 0.16949...,
  -- + 2*(5/59)^3/3 = 250/616137 = 0.0004057..., sum = 0.169897 > 0.1698!
  have hlog_eq : (5 / 3 : ℝ) * log 2 - log 3 = (1 / 3 : ℝ) * log (32 / 27) := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog_eq]
  -- Prove 0.1698 < log (32 / 27), equivalently exp (0.1698) < 32 / 27
  -- Using Real.exp_bound': for |x| ≤ 1, exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4/24 + ...
  -- Actually exp(0.1698) ≤ 1 + x + x^2/2 + x^3/6 + x^4/12 (since x = 0.1698 < 1/2):
  -- 1 + 0.1698 + 0.01441602 + 0.00081595 + 0.00006928 = 1.185101 < 32/27 = 1.185185...
  have hexp : Real.exp (0.1698 : ℝ) < 32 / 27 := by
    have hb := Real.exp_bound (x := (0.1698 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have hlt : (0.1698 : ℝ) < log (32 / 27) := by
    rw [← Real.log_exp (0.1698 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  linarith

/-- The ratio of the simultaneous upper-bound expression to the lower-bound expression
tends to `12` as `N → ∞`. -/
theorem simultaneous_ratio_tendsto_twelve :
    Filter.Tendsto
      (fun N : ℝ => 8 * log (3 * (N - 1)) / binaryDivergence (2 / 3) (1 / N))
      Filter.atTop (nhds 12) := by
  -- Divide numerator and denominator by log N:
  -- num / log N → 8, den / log N → 2/3, so quotient → 8 / (2/3) = 12
  have hlogN : Filter.Tendsto (fun N : ℝ => log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have hinv : Filter.Tendsto (fun N : ℝ => (log N)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlogN
  have hnum : Filter.Tendsto (fun N : ℝ => 8 * log (3 * (N - 1)) / log N)
      Filter.atTop (nhds 8) := by
    have hsplit : (fun N : ℝ => 8 * log (3 * (N - 1)) / log N) =ᶠ[Filter.atTop]
        (fun N : ℝ => 8 + 8 * log (3 * (1 - 1 / N)) * (log N)⁻¹) := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with N hN
      have hNpos : 0 < N := by linarith
      have hlogpos : 0 < log N := Real.log_pos (by linarith)
      have h1 : 3 * (N - 1) = N * (3 * (1 - 1 / N)) := by field_simp [hNpos.ne']
      rw [h1, Real.log_mul hNpos.ne' (by have : 1 / N < 1 := (div_lt_one hNpos).mpr (by linarith); linarith)]
      field_simp [hlogpos.ne']
    rw [Filter.tendsto_congr' hsplit]
    have h1 : Filter.Tendsto (fun N : ℝ => 3 * (1 - 1 / N)) Filter.atTop (nhds 3) := by
      have h0 : Filter.Tendsto (fun N : ℝ => (1 : ℝ) / N) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have := (tendsto_const_nhds (x := (1 : ℝ)).sub h0).const_mul (3 : ℝ)
      simpa using this
    have h2 : Filter.Tendsto (fun N : ℝ => log (3 * (1 - 1 / N))) Filter.atTop (nhds (log 3)) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp h1
    have h3 : Filter.Tendsto (fun N : ℝ => 8 + 8 * log (3 * (1 - 1 / N)) * (log N)⁻¹)
        Filter.atTop (nhds (8 + 8 * log 3 * 0)) :=
      tendsto_const_nhds.add ((h2.const_mul 8).mul hinv)
    simpa using h3
  have hden : Filter.Tendsto (fun N : ℝ => binaryDivergence (2 / 3) (1 / N) / log N)
      Filter.atTop (nhds (2 / 3)) := by
    have hsplit : (fun N : ℝ => binaryDivergence (2 / 3) (1 / N) / log N) =ᶠ[Filter.atTop]
        (fun N : ℝ => (2 / 3 : ℝ) - binaryEntropyNats (1 / 3) * (log N)⁻¹ -
          (1 / 3 : ℝ) * log (1 - 1 / N) * (log N)⁻¹) := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with N hN
      have hNpos : 0 < N := by linarith
      have hlogpos : 0 < log N := Real.log_pos (by linarith)
      rw [forwardGuessing_identity hN]
      have h1 : N - 1 = N * (1 - 1 / N) := by field_simp [hNpos.ne']
      rw [h1, Real.log_mul hNpos.ne' (by have : 1 / N < 1 := (div_lt_one hNpos).mpr (by linarith); linarith)]
      field_simp [hlogpos.ne']
      ring
    rw [Filter.tendsto_congr' hsplit]
    have h1 : Filter.Tendsto (fun N : ℝ => 1 - 1 / N) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun N : ℝ => (1 : ℝ) / N) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub h0
    have h2 : Filter.Tendsto (fun N : ℝ => log (1 - 1 / N)) Filter.atTop (nhds (log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have h3 : Filter.Tendsto (fun N : ℝ => (2 / 3 : ℝ) - binaryEntropyNats (1 / 3) * (log N)⁻¹ -
        (1 / 3 : ℝ) * log (1 - 1 / N) * (log N)⁻¹) Filter.atTop
        (nhds ((2 / 3 : ℝ) - binaryEntropyNats (1 / 3) * 0 - (1 / 3 : ℝ) * log 1 * 0)) :=
      (tendsto_const_nhds (x := (2 / 3 : ℝ)).sub (hinv.const_mul (binaryEntropyNats (1 / 3)))).sub
        ((h2.const_mul (1 / 3 : ℝ)).mul hinv)
    simpa using h3
  have hq : Filter.Tendsto
      (fun N : ℝ => (8 * log (3 * (N - 1)) / log N) / (binaryDivergence (2 / 3) (1 / N) / log N))
      Filter.atTop (nhds (8 / (2 / 3))) := hnum.div hden (by norm_num)
  have heq : (fun N : ℝ => (8 * log (3 * (N - 1)) / log N) /
        (binaryDivergence (2 / 3) (1 / N) / log N)) =ᶠ[Filter.atTop]
      (fun N : ℝ => 8 * log (3 * (N - 1)) / binaryDivergence (2 / 3) (1 / N)) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with N hN
    have hlogpos : 0 < log N := Real.log_pos (by linarith)
    exact div_div_div_cancel_right₀ hlogpos.ne' _ _
  rw [Filter.tendsto_congr' heq] at hq
  simpa [show (8 : ℝ) / (2 / 3) = 12 by norm_num] using hq

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
