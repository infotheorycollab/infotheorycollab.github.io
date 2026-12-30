import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Separation

/-! The numbered results of the paper, in the order and form in which they are printed. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

/-! ### Revelation in a uniformly random order -/

section permutation
variable {n k : ℕ}

/-- The last `m` positions of an ordering of `n` sites. -/
def lastPositions (n m : ℕ) : Finset (Fin n) := univ.filter fun i => n - m ≤ i.val

/-- The sites still unseen at stage `m` when the sites are revealed in the order `σ`. -/
def unseen (m : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (lastPositions n m).map σ.toEmbedding

theorem card_lastPositions {m : ℕ} (hm : m ≤ n) : (lastPositions n m).card = m := by
  have h : (lastPositions n m)ᶜ = univ.filter fun i : Fin n => i.val < n - m := by
    ext i; simp [lastPositions]; omega
  have h2 : (univ.filter fun i : Fin n => i.val < n - m).card = n - m := by
    rw [Fin.card_filter_val_lt]; omega
  have h3 := Finset.card_compl (lastPositions n m)
  rw [h, h2, Fintype.card_fin] at h3
  have h4 : (lastPositions n m).card ≤ n := by simpa using Finset.card_le_univ (lastPositions n m)
  omega

/-- Expectation over a uniformly random ordering `σ` and an independent state drawn from `P`. -/
noncomputable def orderExp (P : ProbDist (Slice n k)) (m : ℕ)
    (Φ : Finset (Fin n) → Slice n k → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), ∑ S, P.pmf S * Φ (unseen m σ) S) / (n.factorial : ℝ)

theorem sum_perm_map (G : Finset (Fin n) → ℝ) {m : ℕ} {U₀ : Finset (Fin n)} (hU₀ : U₀.card = m) :
    ((n.choose m : ℕ) : ℝ) * ∑ σ : Equiv.Perm (Fin n), G (U₀.map σ.toEmbedding) =
      (n.factorial : ℝ) * ∑ U ∈ powersetCard m univ, G U := by
  have h1 : ∀ U ∈ powersetCard m (univ : Finset (Fin n)),
      ∑ σ : Equiv.Perm (Fin n), G (U.map σ.toEmbedding) =
        ∑ σ : Equiv.Perm (Fin n), G (U₀.map σ.toEmbedding) := by
    intro U hU
    have hc : U₀.card = U.card := by rw [hU₀, (Finset.mem_powersetCard.mp hU).2]
    let e : {x // x ∈ U₀} ≃ {x // x ∈ U} := Finset.equivOfCardEq hc
    let τ : Equiv.Perm (Fin n) := e.extendSubtype
    have hτ : U₀.map τ.toEmbedding = U := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact e.extendSubtype_mem y hy
      · rw [Finset.card_map, hc]
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    rw [← hτ, Finset.map_map]
    rfl
  have h2 : ∀ σ : Equiv.Perm (Fin n), ∑ U ∈ powersetCard m univ, G (U.map σ.toEmbedding) =
      ∑ U ∈ powersetCard m univ, G U := by
    intro σ
    refine Finset.sum_bij' (fun U _ => U.map σ.toEmbedding) (fun U _ => U.map σ.symm.toEmbedding)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro U hU; simpa [Finset.mem_powersetCard] using hU
    · intro U hU; simpa [Finset.mem_powersetCard] using hU
    · intro U _; ext x; simp [Finset.mem_map_equiv]
    · intro U _; ext x; simp [Finset.mem_map_equiv]
  have h3 := Finset.sum_congr rfl h1
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_comm] at h3
  rw [← h3]
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Averaging over a random ordering is averaging over a uniformly random unseen set. -/
theorem orderExp_eq_stageExp (P : ProbDist (Slice n k)) {m : ℕ} (hm : m ≤ n)
    (Φ : Finset (Fin n) → Slice n k → ℝ) : orderExp P m Φ = stageExp P m Φ := by
  have h := sum_perm_map (fun U => ∑ S, P.pmf S * Φ U S) (card_lastPositions hm)
  have c0 : ((n.choose m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have c1 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold orderExp stageExp
  rw [Fintype.card_fin, div_eq_div_iff c1 c0, mul_comm, mul_comm _ (n.factorial : ℝ)]
  exact h

end permutation

/-! ### Lemmas 1 to 4 and Proposition 3 -/

/-- Lemma 1. -/
theorem lemma1 {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    n * mlsiConstant n k ≤ dictatorConstant ((k : ℝ) / n) := by
  haveI := slice_nonempty (n := n) (k := k) (by omega)
  rw [mul_mlsiConstant (by omega)]
  exact rescaledMlsi_le_dictatorConstant (by omega) (by omega)

/-- Lemma 2(a). -/
theorem lemma2a : (∀ a t : ℝ, logisticQuotient a t =
      (∫ u in (0 : ℝ)..1, logisticDeriv (a + u * t)) /
        ∫ u in (0 : ℝ)..1, u * logisticDeriv (a + u * t)) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, dictatorConstant p = ⨅ t : ℝ, logisticQuotient (logOdds p) t) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, dictatorConstant p = dictatorConstant (1 - p) ∧
      dictatorConstant p ∈ Set.Icc (1 : ℝ) 2) ∧ dictatorConstant (1 / 2) = 2 :=
  ⟨logisticQuotient_eq_integral, fun _ hp => dictatorConstant_eq_iInf hp,
    fun _ hp => ⟨(dictatorConstant_one_sub hp).symm, one_le_dictatorConstant hp,
      dictatorConstant_le_two hp⟩, dictatorConstant_half⟩

/-- Lemma 2(b). -/
theorem lemma2b : (∀ a t h : ℝ,
      (exp (-(2 * |h|)) * logisticQuotient a t ≤ logisticQuotient (a + h) t ∧
        logisticQuotient (a + h) t ≤ exp (2 * |h|) * logisticQuotient a t) ∧
      (exp (-(2 * |h|)) * logisticQuotient a t ≤ logisticQuotient a (t + h) ∧
        logisticQuotient a (t + h) ≤ exp (2 * |h|) * logisticQuotient a t)) ∧
    ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      |log (dictatorConstant p) - log (dictatorConstant q)| ≤ 2 * |logOdds p - logOdds q| :=
  ⟨fun a t h => ⟨logisticQuotient_shift_left a t h, logisticQuotient_shift_right a t h⟩,
    fun _ hp _ hq => abs_log_dictatorConstant_sub_le hp hq⟩

/-- Lemma 2(c). -/
theorem lemma2c {q : ℝ} (hq : 0 < q) (hhalf : q ≤ 1 / 2) :
    (dictatorConstant q - 1) * log (1 / q) ≤ 2 := dictatorConstant_sub_one_mul_log_le hq hhalf

/-- Lemma 2(d). -/
theorem lemma2d : (∀ p : ℝ, 0 < p → p ≤ 1 / 2 → 1 + 1 / (1 + log (1 / p)) ≤ dictatorConstant p) ∧
    ∃ C L₀ : ℝ, ∀ p ∈ Set.Ioo (0 : ℝ) 1, L₀ ≤ log (1 / p) →
      |dictatorConstant p - (1 + 1 / log (1 / p))| ≤
        C * (log (log (1 / p)) / log (1 / p) ^ 2) := by
  refine ⟨fun p h0 h1 => dictatorConstant_lower ⟨h0, by linarith⟩ h1, ?_⟩
  obtain ⟨C, hC⟩ := dictatorConstant_sparse_expansion
  exact ⟨C, 4, hC⟩

/-- Lemma 3. -/
theorem lemma3 {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m - 1) (hm : 2 ≤ m) (P : ProbDist (Slice m r))
    (hP : ∀ s, 0 < P.pmf s) :
    (∑ i, ∑ j ∈ univ.erase i, siteFlux P i j * log (siteFlux P i j / siteFlux P j i)) ≤
      m * swapEnergy P ∧ marginalKL P ≤ 2 * swapEnergy P := by
  constructor
  · have h := twoSite_projection_sum P hP
    rw [Fintype.card_fin] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
    exact Finset.sum_erase _ (by simp)
  · exact marginalKL_le_two_swapEnergy (by omega) (by rw [Fintype.card_fin]; omega) P hP

/-- Lemma 4. -/
theorem lemma4 {q x : ℝ} (hq : 0 < q) (hhalf : q ≤ 1 / 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    dictatorConstant q * binaryKL x q ≤ (x - q) * clippedShift q x ∧
    (q / 16 < q / (16 * (1 - q)) ∧ q / (16 * (1 - q)) ≤ clippedOdds q x ∧ clippedOdds q x ≤ 16) ∧
    (min q x ≤ clippedProb q x ∧ clippedProb q x ≤ max q x) ∧
    (q / 16 < clippedProb q x ∧ clippedProb q x ≤ 16 / 17) ∧
    |oddsShift q x| ≤ 34 * |x - q| ∧
    x * (1 - x) * |invOddsShift q x| ≤ 2 * |x - q| / q ∧
    x * (1 - x) * invOddsShift q x ^ 2 ≤ 32 * binaryKL x q / q ^ 2 :=
  ⟨clippedShift_energy hq hhalf hx, clippedOdds_bounds hq hhalf, clippedProb_between hq hhalf hx,
    clippedProb_bounds hq hhalf, abs_oddsShift_le hq hhalf hx, mul_abs_invOddsShift_le hq hhalf hx,
    mul_sq_invOddsShift_le hq hhalf hx⟩

/-- Proposition 3. -/
theorem proposition3 {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m - 1)
    (P : ProbDist (Slice m r)) (hP : ∀ s, 0 < P.pmf s) :
    dictatorConstant ((r : ℝ) / m) * marginalKL P ≤
      swapEnergy P + 68 * marginalKL P / (m * min ((r : ℝ) / m) (1 - (r : ℝ) / m)) +
        136 * √2 * √(m * marginalKL P * covEnergy P / min ((r : ℝ) / m) (1 - (r : ℝ) / m)) :=
  local_slice_inequality hm (by omega) (by omega) P hP

/-! ### Lemma 5 -/

section lemma5
variable {n k : ℕ} {P : ProbDist (Slice n k)} (hP : ∀ s, 0 < P.pmf s)
include hP

/-- Lemma 5(a). -/
theorem lemma5a [Nonempty (Slice n k)] (hn : 2 ≤ n) :
    klNats P uniformSlice = ∑ m ∈ Icc 2 n,
      orderExp P m fun U S => marginalKL (condLaw P hP U S) / m := by
  have h := kl_chain_rule hP (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h
  rw [h]
  exact Finset.sum_congr rfl fun m hm => (orderExp_eq_stageExp P (Finset.mem_Icc.mp hm).2 _).symm

/-- Lemma 5(b). The expectation on the right is that of `g(1 + H)` with `H` hypergeometric:
population `n - 2`, `k - 1` successes, `m - 2` draws. -/
theorem lemma5b (hk : 1 ≤ k) (hkn : k ≤ n - 1) {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∀ g : ℕ → ℝ, (orderExp P m fun U S => swapEnergy (condLaw P hP U S) * g (S.val ∩ U).card) =
      ((m : ℝ) - 1) / ((n : ℝ) - 1) * swapEnergy P *
        hypExp (k - 1) (n - k - 1) (m - 2) (fun h => g (1 + h))) ∧
    (orderExp P m fun U S => marginalKL (condLaw P hP U S) / m) ≤
      2 * ((m : ℝ) - 1) / (m * ((n : ℝ) - 1)) * swapEnergy P ∧
    2 * ((m : ℝ) - 1) / (m * ((n : ℝ) - 1)) * swapEnergy P ≤ 2 * swapEnergy P / n := by
  have hkn' : k < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine ⟨fun g => ?_, ?_, ?_⟩
  · have h := energy_reweight hP (by omega) hkn' hm (by simpa using hmn) g
    rw [Fintype.card_fin] at h
    rw [orderExp_eq_stageExp P hmn, h]
  · have h := stage_marginalKL_le hP (by omega) hkn' hm (by simpa using hmn)
    rw [Fintype.card_fin] at h
    rw [orderExp_eq_stageExp P hmn]
    exact h
  · have hE := swapEnergy_nonneg P hP
    have h1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith [mul_nonneg hE (sub_nonneg.mpr h2)]

/-- Lemma 5(c), conditional recursion. Given the history (that is, given `U` and the values of `S`
outside `U`), the next site is uniform in `U` and the state is drawn from the conditional law. -/
theorem lemma5c_recursion {m : ℕ} (hm : 2 ≤ m) {U : Finset (Fin n)} (hU : U.card = m)
    (S : Slice n k) :
    condExp P U S (fun S' => (∑ i ∈ U, marginalVar (condLaw P hP (U.erase i) S')) / m) =
      (1 - 1 / ((m : ℝ) - 1) ^ 2) * marginalVar (condLaw P hP U S) +
        covEnergy (condLaw P hP U S) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have h := condExp_marginalVar hP S (m := m) (by omega) hU
  push_cast
  rw [add_sub_cancel_right]
  exact h

/-- Lemma 5(c), the summed identity and bound. -/
theorem lemma5c_sum (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (∑ m ∈ Icc 2 n, (orderExp P m fun U S => covEnergy (condLaw P hP U S)) =
      -marginalVar P + ∑ m ∈ Icc 2 n,
        (orderExp P m fun U S => marginalVar (condLaw P hP U S)) / ((m : ℝ) - 1) ^ 2) ∧
    ∑ m ∈ Icc 2 n, (orderExp P m fun U S => covEnergy (condLaw P hP U S)) ≤ swapEnergy P / n := by
  have e1 : ∑ m ∈ Icc 2 n, (orderExp P m fun U S => covEnergy (condLaw P hP U S)) =
      ∑ m ∈ Icc 2 n, (stageExp P m fun U S => covEnergy (condLaw P hP U S)) :=
    Finset.sum_congr rfl fun m hm => orderExp_eq_stageExp P (Finset.mem_Icc.mp hm).2 _
  have e2 : ∑ m ∈ Icc 2 n,
        (orderExp P m fun U S => marginalVar (condLaw P hP U S)) / ((m : ℝ) - 1) ^ 2 =
      ∑ m ∈ Icc 2 n,
        (stageExp P m fun U S => marginalVar (condLaw P hP U S)) / ((m : ℝ) - 1) ^ 2 :=
    Finset.sum_congr rfl fun m hm => by rw [orderExp_eq_stageExp P (Finset.mem_Icc.mp hm).2]
  rw [e1, e2]
  have h1 := sum_stage_cov hP (by rw [Fintype.card_fin]; omega)
  have h2 := sum_stage_cov_le hP (by omega) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

end lemma5

/-! ### Lemma 6 -/

section lemma6
variable {n k : ℕ} {P : ProbDist (Slice n k)} (hP : ∀ s, 0 < P.pmf s)
include hP

/-- Lemma 6(a). Here `drawInfo P (j - 1)` is `h_j`. -/
theorem lemma6a [Nonempty (Slice n k)] (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    klNats P uniformSlice = ∑ j ∈ Icc 1 k, drawInfo P (j - 1) ∧
    (∀ j, 1 ≤ j → j + 1 ≤ k → drawInfo P (j - 1) ≤ drawInfo P j) ∧
    klNats P uniformSlice / k ≤ drawInfo P (k - 1) := by
  have hkn' : k ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine ⟨?_, fun j hj hjk => ?_, le_last_drawInfo hP hkn' (by omega)⟩
  · rw [sum_drawInfo hP hkn']
    refine Finset.sum_bij' (fun j _ => j + 1) (fun j _ => j - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j _; simp
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Nat.sub_add_cancel hj.1
    · intro j _; simp
  · have := drawInfo_mono hP hkn' (j := j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this

/-- Lemma 6(b). -/
theorem lemma6b (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    swapEnergy P = (k : ℝ) * ((n : ℝ) - k + 1) / n *
      ∑ B ∈ powersetCard (k - 1) univ, drawMass P B *
        ((∑ i ∈ Bᶜ, nextDraw P B i * log (nextDraw P B i / (1 / (Bᶜ.card : ℝ)))) +
          ∑ i ∈ Bᶜ, 1 / (Bᶜ.card : ℝ) * log (1 / (Bᶜ.card : ℝ) / nextDraw P B i)) := by
  have h := last_draw_identity hP (by omega) (by rw [Fintype.card_fin]; omega)
  rwa [Fintype.card_fin] at h

end lemma6

/-! ### Appendix lemmas -/

/-- Lemma 7. -/
theorem lemma7 {q : ℝ} (hq : 0 < q) (hhalf : q ≤ 1 / 2) :
    (dictatorConstant q - 1) * log (1 / q) ≤ 2 ∧
      logOdds q + dictatorConstant q * log (1 / q) / (1 - q) ≤ 4 * log 2 := by
  refine ⟨dictatorConstant_sub_one_mul_log_le hq hhalf, ?_⟩
  rw [mul_div_assoc]
  exact logOdds_add_clipUpper_le hq hhalf

/-- Lemma 8. -/
theorem lemma8 {x q : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (x - q) ^ 2 ≤ binaryKL x q ∧ (x - q) ^ 2 / (2 * max x q) ≤ binaryKL x q :=
  binaryKL_quadratic_lower hx hq

/-- Lemma 9. -/
theorem lemma9 {M t : ℝ} (hM : 1 ≤ M) (ht : 0 < t) (htM : t ≤ M) :
    t * log t - t + 1 ≤ (1 + log M) * (t - 1 - log t) :=
  scalar_reverse_to_forward_KL hM ht htM

/-! ### Propositions 1 and 2 -/

/-- Proposition 1. -/
theorem proposition1 :
    (∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n - 1 →
      1 ≤ n * phiGrid n k / dictatorConstant ((k : ℝ) / n) ∧
        n * phiGrid n k / dictatorConstant ((k : ℝ) / n) ≤ exp (1 / (n : ℝ))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      |mlsiConstant n k / phiGrid n k - 1| ≤ ε :=
  ⟨fun _ _ hn hk hkn => proposition1_ratio hn hk hkn, proposition1_limit⟩

/-- Proposition 2. Each `RadialWitness` says that the radial law with the printed weights has
`I/D` below the printed value. The fourth weight is unused when `k = 2`. -/
theorem proposition2 :
    (RadialWitness 4 2 (weights 1 2 5 1) 1.989381 ∧ (4 : ℕ) * mlsiConstant 4 2 < 1.989381 ∧
      (1.989381 : ℝ) < 2 ∧ dictatorConstant (1 / 2) = 2) ∧
    (RadialWitness 5 2 (weights 3 7 21 1) 1.981889 ∧ (5 : ℕ) * mlsiConstant 5 2 < 1.981889 ∧
      (1.981889 : ℝ) < 1.985 ∧ (1.985 : ℝ) ≤ dictatorConstant (2 / 5)) ∧
    (RadialWitness 6 3 (weights 13 25 53 134) 1.999222 ∧ (6 : ℕ) * mlsiConstant 6 3 < 1.999222 ∧
      (1.999222 : ℝ) < 2 ∧ dictatorConstant (1 / 2) = 2) :=
  ⟨separation_42, separation_52, separation_63⟩

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
