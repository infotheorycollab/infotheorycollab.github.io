import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.HiResBT
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MomentInequality

/-!
# Theorem 5(1) (`thm:lowrate-exact`): Non-Asymptotic Low-Rate Bound & Exact Leading Constant

Proves:
1. One-encoder coding achievability (`one_encoder_in_bt`, `one_encoder_ts_in_closure`).
2. Non-asymptotic low-rate lower bound (`lowrate_finite_bound`, Eq. (42)):
   for every `ε ∈ (0, 1/2)`,
   `R_sum^{BT}(1/2 - ε, 1/2 - ε) ≥ (√(1 + 16 η ε² / κ(ρ)) - 1) / (4 η ln 2)`,
   where `c = 1 - ρ² / 2`, `η = ρ² / (2 c²)`.
3. Exact leading low-rate constant (`lowrate_exact_limit`, Eq. (43)):
   `lim_{ε ↓ 0} R_sum^{BT}(1/2 - ε, 1/2 - ε) / ε² = 2 / (κ(ρ) ln 2) = (2 / ln 2) min(2, (1 - p)⁻²)`.
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. One-Encoder Coding Achievability -/

/-- Mode A (one-encoder coding at distortion `q ∈ [0, 1/2]`):
    `U₁ = X₁ ⊕ Bern(q)`, `U₂ = const`, `g₁ = g₂ = U₁` achieves `(q, p ★ q)` at rate `(1 - h(q), 0)`
    inside `bergerTungInnerBound`. -/
theorem one_encoder_modeA_in_bt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    (1 - binaryEntropy q, 0) ∈
      bergerTungInnerBound (dsbsDist p hp0 hp1) binHamming binHamming q (binaryConv p q) := by
  let P₁ : ProbDist (Fin 2) := ProbDist.uniform
  let P₂ : ProbDist (Fin 1) := ProbDist.uniform
  let a : Fin 2 → ℝ := fun i => if i = 0 then 1 - 2 * q else -(1 - 2 * q)
  let b : Fin 1 → ℝ := fun _ => 0
  have ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1 := fun i => by fin_cases i <;> simp [a] <;> constructor <;> linarith
  have hb : ∀ j, -1 ≤ b j ∧ b j ≤ 1 := fun _ => by norm_num [b]
  have ha0 : ∑ i : Fin 2, P₁.pmf i * a i = 0 := by simp [P₁, ProbDist.uniform, Fin.sum_univ_two, a]; ring
  have hb0 : ∑ j : Fin 1, P₂.pmf j * b j = 0 := by simp [b]
  let Q := btFromPosteriorMeans hp0 hp1 P₁ P₂ a b ha hb ha0 hb0
  obtain ⟨hmarg, hmk1, hmk2, hU₁, hU₂, haQ, hbQ⟩ :=
    posterior_mean_converse hp0 hp1 P₁ P₂ a b ha hb ha0 hb0
  let g₁ : Fin 2 × Fin 1 → Bool := fun u => decide (u.1 = 1)
  have hP1_pos : ∀ i : Fin 2, 0 < P₁.pmf i := fun _ => by simp [P₁, ProbDist.uniform]
  have hd₁ : (∑ t, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2))) ≤ q := by
    have hsum1 : ∑ t : Bool × Bool × Fin 2 × Fin 1, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2)) =
        ∑ xu : Bool × Fin 2, (Q.map (fun t => (t.1, t.2.2.1))).pmf xu * binHamming.dist xu.1 (decide (xu.2 = 1)) := by
      rw [← sum_pmf_mul_comp Q (fun t => (t.1, t.2.2.1)) (fun xu => binHamming.dist xu.1 (decide (xu.2 = 1)))]
    rw [hsum1, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fin.sum_univ_two, binHamming, decide_eq_true_eq,
      Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      mul_zero, mul_one, zero_add, add_zero]
    have haQ0 : btPosteriorA Q 0 = a 0 := haQ 0 (hP1_pos 0)
    have haQ1 : btPosteriorA Q 1 = a 1 := haQ 1 (hP1_pos 1)
    rw [pmf_X1_U1_eq Q true 0, pmf_X1_U1_eq Q false 1, hU₁, haQ0, haQ1]
    simp [P₁, ProbDist.uniform, a, boolSign, Fintype.card_fin]
  have hd₂ : (∑ t, Q.pmf t * binHamming.dist t.2.1 (g₁ (t.2.2.1, t.2.2.2))) ≤ binaryConv p q := by
    have hsum2 : ∑ t : Bool × Bool × Fin 2 × Fin 1, Q.pmf t * binHamming.dist t.2.1 (g₁ (t.2.2.1, t.2.2.2)) =
        ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ u₁ : Fin 2, ∑ u₂ : Fin 1,
          Q.pmf (x₁, x₂, u₁, u₂) * binHamming.dist x₂ (decide (u₁ = 1)) := by
      dsimp only [g₁]; simp only [Fintype.sum_prod_type]
    rw [hsum2]
    simp [Fintype.sum_bool, Fin.sum_univ_two, Q, btFromPosteriorMeans, P₁, P₂, ProbDist.uniform,
      dsbsDist, a, b, boolSign, binHamming, binaryConv]
    ring_nf; exact le_rfl
  obtain ⟨hmem, hsum⟩ := mem_bergerTungInnerBound_corner _ binHamming binHamming Q g₁ g₁
    hmarg hmk1 hmk2 hd₁ hd₂
  -- `U₂` is constant (`Fin 1`), so `I(X₂; U₂) = 0` and `I(X₁, X₂; U₁, U₂) = I(X₁; U₁) = 1 - h(q)`!
  have hI2 : mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) = 0 := by
    rw [bt_mutualInfo_X2_U2 hp0 hp1 Q hmarg, hU₂]
    have hP2_pos : 0 < P₂.pmf 0 := by simp [P₂, ProbDist.uniform]
    have hbQ0 : btPosteriorB Q 0 = b 0 := hbQ 0 hP2_pos
    simp [Fin.sum_univ_one, P₂, ProbDist.uniform, Fintype.card_fin, hbQ0, b, phiBits]; rw [← one_div, binaryEntropy_half]; ring
  have hIall : mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) = 1 - binaryEntropy q := by
    rw [bt_mutualInfo_X1X2_U1U2 hp0 hp1 Q hmarg hmk1 hmk2, hU₁, hU₂]
    have hP2_pos : 0 < P₂.pmf 0 := by simp [P₂, ProbDist.uniform]
    have hpsi0 : psiBits 0 = 0 := by simp [psiBits, log2]
    have haQ0 : btPosteriorA Q 0 = a 0 := haQ 0 (hP1_pos 0)
    have haQ1 : btPosteriorA Q 1 = a 1 := haQ 1 (hP1_pos 1)
    have hbQ0 : btPosteriorB Q 0 = b 0 := hbQ 0 hP2_pos
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, haQ0, haQ1, hbQ0, P₁, P₂, ProbDist.uniform,
      Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, a, b, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, mul_zero, hpsi0, phiBits]
    rw [show (1 + (1 - 2 * q)) / 2 = 1 - q by ring, show (1 + -(1 - 2 * q)) / 2 = q by ring,
        ← binaryEntropy_symm q, show (1 + (0 : ℝ)) / 2 = 1 / 2 by ring, binaryEntropy_half]
    ring
  have hI1 : condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))) = 1 - binaryEntropy q := by
    linarith
  rw [hI1, hI2] at hmem
  exact hmem

/-- Mirror Mode B: achieves `(p ★ q, q)` at rate `(0, 1 - h(q))` inside `bergerTungInnerBound`. -/
theorem one_encoder_modeB_in_bt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    (0, 1 - binaryEntropy q) ∈
      bergerTungInnerBound (dsbsDist p hp0 hp1) binHamming binHamming (binaryConv p q) q := by
  obtain ⟨hr1, hr2, kU₁, kU₂, Q, g₁, g₂, hmarg, hmk1, hmk2, hd1, hd2, hR1, hR2, hR12⟩ :=
    one_encoder_modeA_in_bt hp0 hp1 hq0 hq1
  -- Swap `(X₁, U₁) ↔ (X₂, U₂)` in `Q`!
  let Qs : ProbDist (Bool × Bool × Fin kU₂ × Fin kU₁) :=
    Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))
  have hmarg_s : Qs.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1 := by
    dsimp only [Qs]; rw [map_comp_eq]
    have : Q.map (fun t => (t.2.1, t.1)) = (dsbsDist p hp0 hp1).map Prod.swap := by
      rw [← hmarg, map_comp_eq]; rfl
    change Q.map (fun t => (t.2.1, t.1)) = dsbsDist p hp0 hp1
    rw [this]
    refine probDist_ext fun ⟨x₁, x₂⟩ => by cases x₁ <;> cases x₂ <;> simp [ProbDist.map, Fintype.sum_prod_type, Fintype.sum_bool, dsbsDist]
  refine ⟨hr2, hr1, kU₂, kU₁, Qs, fun u => g₂ (u.2, u.1), fun u => g₁ (u.2, u.1), hmarg_s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Qs]; rw [map_comp_eq]; exact hmk2
  · dsimp only [Qs]; rw [map_comp_eq]; exact hmk1
  · dsimp only [Qs]; rw [← sum_pmf_mul_comp]; exact hd2
  · dsimp only [Qs]; rw [← sum_pmf_mul_comp]; exact hd1
  · dsimp only [Qs]; rw [map_comp_eq]; exact hR2
  · dsimp only [Qs]; rw [map_comp_eq]; exact hR1
  · have hmi : mutualInfo (Qs.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) =
        mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) := by
      dsimp only [Qs]; rw [map_comp_eq]
      let e1 : (Bool × Bool) ≃ (Bool × Bool) := Equiv.prodComm _ _
      let e2 : (Fin kU₁ × Fin kU₂) ≃ (Fin kU₂ × Fin kU₁) := Equiv.prodComm _ _
      let e := Equiv.prodCongr e1 e2
      have : Q.map ((fun t : Bool × Bool × Fin kU₂ × Fin kU₁ => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) ∘
          fun t : Bool × Bool × Fin kU₁ × Fin kU₂ => (t.2.1, t.1, t.2.2.2, t.2.2.1)) =
          (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e := by rw [map_comp_eq]; rfl
      rw [this]; unfold mutualInfo
      rw [shannonEntropy_map_equiv e]
      have hf : ((Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e).fst =
          (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).fst.map e1 := by
        rw [← map_fst_eq_fst, map_comp_eq, ← map_fst_eq_fst, map_comp_eq, map_comp_eq, map_comp_eq]; rfl
      have hs : ((Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e).snd =
          (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).snd.map e2 := by
        rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd, map_comp_eq, map_comp_eq, map_comp_eq]; rfl
      rw [hf, hs, shannonEntropy_map_equiv e1, shannonEntropy_map_equiv e2]
    rw [hmi]; linarith

/-- Equal `1/2`-`1/2` time-sharing of Mode A and Mode B achieves symmetric distortion `D ∈ [p/2, 1/2]`
    at sum rate `1 - h((2 D - p) / (2 (1 - p)))` inside `InBergerTungClosure`. -/
theorem one_encoder_ts_in_closure {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD_lo : p / 2 ≤ D) (hD_hi : D ≤ 1 / 2) :
    let q := (2 * D - p) / (2 * (1 - p))
    InBergerTungClosure (dsbsDist p hp0.le (by linarith)) binHamming binHamming
      ((1 - binaryEntropy q) / 2) ((1 - binaryEntropy q) / 2) D D := by
  intro q ε hε
  have h1p : 0 < 1 - p := by linarith
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  have hq1 : q ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have havg_d : (q + binaryConv p q) / 2 = D := by
    unfold binaryConv
    have hq_eq : q * (2 * (1 - p)) = 2 * D - p := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨2, fun _ => 1 / 2,
    fun i => if i = 0 then 1 - binaryEntropy q else 0,
    fun i => if i = 0 then 0 else 1 - binaryEntropy q,
    fun i => if i = 0 then q else binaryConv p q,
    fun i => if i = 0 then binaryConv p q else q,
    fun _ => by norm_num, by simp [Fin.sum_univ_two], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · simpa using one_encoder_modeA_in_bt hp0.le (by linarith) hq0 hq1
    · simpa using one_encoder_modeB_in_bt hp0.le (by linarith) hq0 hq1
  · simp [Fin.sum_univ_two]; linarith
  · simp [Fin.sum_univ_two]; linarith
  · simp [Fin.sum_univ_two]; linarith
  · simp [Fin.sum_univ_two]; linarith

/-! ### 2. Theorem 5(1): Non-Asymptotic Low-Rate Bound & Exact Leading Constant -/

/-- Concavity of `τ ↦ √(τ + η τ²)` on `[0, ∞)` for `η ≥ 0`. -/
private lemma concaveOn_sqrt_quad {η : ℝ} (hη : 0 ≤ η) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun τ => Real.sqrt (τ + η * τ ^ 2)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hA : 0 ≤ x + η * x ^ 2 := by nlinarith [sq_nonneg x]
  have hB : 0 ≤ y + η * y ^ 2 := by nlinarith [sq_nonneg y]
  have hLHS : 0 ≤ a * Real.sqrt (x + η * x ^ 2) + b * Real.sqrt (y + η * y ^ 2) :=
    add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq hLHS]
  refine Real.sqrt_le_sqrt ?_
  -- Expand `(a √(x + η x²) + b √(y + η y²))² ≤ (a x + b y) + η (a x + b y)²`!
  -- Using `2 √(x + η x²) √(y + η y²) = 2 √(x y (1 + η x)(1 + η y)) ≤ (x + y) + 2 η x y`?
  -- Wait: `(1 + η x)(1 + η y) ≤ (1 + η (x + y) / 2)²`? No, check `(x + η x²)(y + η y²)`:
  -- We need `2 a b √(x + η x²) √(y + η y²) ≤ a b (x + y + 2 η x y)`?
  -- WAIT: `((x + y)/2 + η x y)² - (x + η x²)(y + η y²) = ((x - y)/2)² ≥ 0`!
  -- CHECK THAT IDENTITY!
  -- `((x + y) / 2 + η x y)² - (x + η x²)(y + η y²) = (x - y)² / 4 + η x y (x + y) + η² x² y² - (x y + η x y (x + y) + η² x² y²) = (x - y)² / 4 ≥ 0`!!
  -- WHAT A GORGEOUS 1-LINE ALGEBRAIC PROOF OF CONCAVITY!!
  have hgm : Real.sqrt (x + η * x ^ 2) * Real.sqrt (y + η * y ^ 2) ≤ (x + y) / 2 + η * x * y := by
    rw [← Real.sqrt_mul hA]
    have hnn : 0 ≤ (x + y) / 2 + η * x * y := by positivity
    rw [← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg (x - y)]
  have hsq1 : (a * Real.sqrt (x + η * x ^ 2) + b * Real.sqrt (y + η * y ^ 2)) ^ 2 =
      a ^ 2 * (x + η * x ^ 2) + b ^ 2 * (y + η * y ^ 2) +
      2 * a * b * (Real.sqrt (x + η * x ^ 2) * Real.sqrt (y + η * y ^ 2)) := by
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  rw [hsq1]
  have h1 : 2 * a * b * (Real.sqrt (x + η * x ^ 2) * Real.sqrt (y + η * y ^ 2)) ≤
      2 * a * b * ((x + y) / 2 + η * x * y) :=
    mul_le_mul_of_nonneg_left hgm (by positivity)
  have h2 : a ^ 2 * (x + η * x ^ 2) + b ^ 2 * (y + η * y ^ 2) + 2 * a * b * ((x + y) / 2 + η * x * y) =
      (a + b) * (a * x + b * y) + η * (a * x + b * y) ^ 2 := by ring
  rw [hab, one_mul] at h2
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 5(1)** (`lowrate_finite_bound`, Eq. (42)):
    For every `p ∈ (0, 1/2)` with `ρ = 1 - 2p`, `c = 1 - ρ² / 2`, `η = ρ² / (2 c²)`,
    and every `ε ∈ (0, 1/2)`,
    `(√(1 + 16 η ε² / κ(ρ)) - 1) / (4 η ln 2) ≤ R_sum^{BT}(1/2 - ε, 1/2 - ε)`. -/
theorem lowrate_finite_bound {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let ρ := rho p
    let c := 1 - ρ ^ 2 / 2
    let η := ρ ^ 2 / (2 * c ^ 2)
    (Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) - 1) / (4 * η * Real.log 2) ≤
      minSumRateBT p hp0.le (by linarith) (1 / 2 - ε) (1 / 2 - ε) := by
  intro ρ c η
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < ρ := by unfold ρ rho; linarith
  have hρ1 : ρ < 1 := by unfold ρ rho; linarith
  have hc_pos : 0 < c := by dsimp only [c]; nlinarith
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hκ_pos : 0 < kappa ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  -- Step 1: Single-component bound `F_ρ ≤ g_ρ * √(τ + η τ²)` where `τ = (2 ln 2) * S₀`.
  have hsingle : ∀ {kU₁ kU₂ : ℕ} (Q : ProbDist (Bool × Bool × Fin kU₁ × Fin kU₂))
      (g₁ g₂ : Fin kU₁ × Fin kU₂ → Bool) (r₁ r₂ δ₁ δ₂ : ℝ),
      Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) →
      condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 →
      condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 →
      (∑ t, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2))) ≤ δ₁ →
      (∑ t, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2))) ≤ δ₂ →
      mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) ≤ r₁ + r₂ →
      2 * (1 - δ₁ - δ₂) ≤ gRho ρ * Real.sqrt ((2 * Real.log 2 * (r₁ + r₂)) + η * (2 * Real.log 2 * (r₁ + r₂)) ^ 2) := by
    intro kU₁ kU₂ Q g₁ g₂ r₁ r₂ δ₁ δ₂ hmarg hmk1 hmk2 hd1 hd2 hsum
    set P₁ := margU₁ Q
    set P₂ := margU₂ Q
    set a := btPosteriorA Q
    set b := btPosteriorB Q
    set S₀ := mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))))
    set τ := 2 * Real.log 2 * S₀
    set S2 := (∑ u₁ : Fin kU₁, P₁.pmf u₁ * a u₁ ^ 2) + (∑ u₂ : Fin kU₂, P₂.pmf u₂ * b u₂ ^ 2)
    set F := ∑ u₁ : Fin kU₁, ∑ u₂ : Fin kU₂, P₁.pmf u₁ * P₂.pmf u₂ * (|a u₁ + ρ * b u₂| + |ρ * a u₁ + b u₂|)
    have hI1 := bt_mutualInfo_X1_U1 hp0.le (by linarith) Q hmarg
    have hI2 := bt_mutualInfo_X2_U2 hp0.le (by linarith) Q hmarg
    have hIu := bt_mutualInfo_U1_U2 hp0.le (by linarith) Q hmarg hmk1 hmk2
    have hIall := bt_mutualInfo_X1X2_U1U2 hp0.le (by linarith) Q hmarg hmk1 hmk2
    -- 1. `I(U₁; U₂) ≤ ρ² I(X₁; U₁)` and `I(U₁; U₂) ≤ ρ² I(X₂; U₂)` via data processing `I(U₁; U₂) ≤ I(X₂; U₁) = E[φ(ρ A)] ≤ ρ² E[φ(A)]`!
    have hI_X2_U1 : mutualInfo (Q.map (fun t => (t.2.1, t.2.2.1))) =
        ∑ u₁ : Fin kU₁, P₁.pmf u₁ * phiBits (ρ * a u₁) := by
      -- Since `U₁ - X₁ - X₂`, `P(X₂ = x₂, U₁ = u₁) = P(u₁) (1 + ρ a(u₁) S(x₂)) / 2`!
      have hpmf : ∀ (x₂ : Bool) (u₁ : Fin kU₁),
          (Q.map (fun t => (t.2.1, t.2.2.1))).pmf (x₂, u₁) =
            P₁.pmf u₁ * (1 + ρ * a u₁ * boolSign x₂) / 2 := by
        intro x₂ u₁; classical
        have hsum_pmf : (Q.map (fun t => (t.2.1, t.2.2.1))).pmf (x₂, u₁) =
            ∑ x₁ : Bool, ∑ u₂ : Fin kU₂, Q.pmf (x₁, x₂, u₁, u₂) := by
          unfold ProbDist.map; dsimp only; simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_eq_single x₂]
          · rw [Finset.sum_eq_single u₁]
            · refine Finset.sum_congr rfl fun u₂ _ => by simp
            · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_pmf]
        simp_rw [bt_joint_pmf_sign_factor hp0.le (by linarith) Q hmarg hmk1 hmk2]
        have hsum_u2 : ∀ x₁ : Bool, ∑ u₂ : Fin kU₂, P₁.pmf u₁ * P₂.pmf u₂ *
            ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + a u₁ * boolSign x₁) *
            (1 + b u₂ * boolSign x₂) =
            P₁.pmf u₁ * ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + a u₁ * boolSign x₁) := by
          intro x₁
          have h1 : ∀ u₂ : Fin kU₂, P₁.pmf u₁ * P₂.pmf u₂ *
              ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + a u₁ * boolSign x₁) *
              (1 + b u₂ * boolSign x₂) =
              (P₁.pmf u₁ * ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + a u₁ * boolSign x₁)) *
              (P₂.pmf u₂ + boolSign x₂ * (P₂.pmf u₂ * b u₂)) := fun _ => by ring
          simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, P₂.sum_one]
          rw [show ∑ u₂ : Fin kU₂, P₂.pmf u₂ * b u₂ = 0 from btPosteriorB_mean_zero hp0.le (by linarith) Q hmarg,
            mul_zero, add_zero, mul_one]
        change ∑ x₁ : Bool, ∑ u₂ : Fin kU₂, P₁.pmf u₁ * P₂.pmf u₂ * ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + a u₁ * boolSign x₁) * (1 + b u₂ * boolSign x₂) = _
        simp_rw [hsum_u2, Fintype.sum_bool, boolSign]
        cases x₂ <;> simp [boolSign] <;> ring
      -- Now evaluate `mutualInfo` just like `bt_mutualInfo_X1_U1`!
      set PX2U1 := Q.map (fun t => (t.2.1, t.2.2.1))
      have hfst : PX2U1.fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
        refine probDist_ext fun x₂ => ?_
        have : PX2U1.fst = (dsbsDist p hp0.le (by linarith)).snd := by
          rw [← map_fst_eq_fst, map_comp_eq, ← map_snd_eq_snd, ← hmarg, map_comp_eq]; rfl
        rw [this]; cases x₂ <;> simp [ProbDist.snd, dsbsDist, ProbDist.bernoulli] <;> ring
      have hsnd : PX2U1.snd = P₁ := by rw [← map_snd_eq_snd, map_comp_eq]; rfl
      unfold mutualInfo; rw [hfst, shannonEntropy_bernoulli, binaryEntropy_half, hsnd]
      have hsum1 : (1 : ℝ) = ∑ u₁ : Fin kU₁, P₁.pmf u₁ := P₁.sum_one.symm
      unfold shannonEntropy; rw [Fintype.sum_prod_type_right]
      have hterm : ∀ u₁ : Fin kU₁,
          P₁.pmf u₁ + negPLogP (P₁.pmf u₁) - ∑ x₂ : Bool, negPLogP (PX2U1.pmf (x₂, u₁)) =
          P₁.pmf u₁ * phiBits (ρ * a u₁) := by
        intro u₁
        set q := P₁.pmf u₁
        have hq_nn : 0 ≤ q := P₁.nonneg u₁
        have ha := btPosteriorA_mem_Icc Q u₁
        have hscale : ∀ r : ℝ, 0 ≤ r → negPLogP (q * r) = q * negPLogP r + r * negPLogP q := by
          intro r hr
          rcases hq_nn.eq_or_lt with hq0 | hqpos; · rw [← hq0]; simp [negPLogP]
          rcases hr.eq_or_lt with hr0 | hrpos; · rw [← hr0]; simp [negPLogP]
          have hqr := mul_pos hqpos hrpos
          simp only [negPLogP, not_le.mpr hqr, not_le.mpr hqpos, not_le.mpr hrpos, ↓reduceIte, log2]
          rw [Real.log_mul hqpos.ne' hrpos.ne']; ring
        rw [Fintype.sum_bool]
        have hf : PX2U1.pmf (false, u₁) = q * ((1 + ρ * a u₁) / 2) := by rw [hpmf]; simp [boolSign, q]; ring
        have ht : PX2U1.pmf (true, u₁) = q * ((1 - ρ * a u₁) / 2) := by rw [hpmf]; simp [boolSign, q]; ring
        rw [hf, ht, hscale ((1 + ρ * a u₁) / 2) (by nlinarith [ha.1, ha.2]),
            hscale ((1 - ρ * a u₁) / 2) (by nlinarith [ha.1, ha.2])]
        unfold phiBits binaryEntropy
        rw [show 1 - (1 + ρ * a u₁) / 2 = (1 - ρ * a u₁) / 2 by ring]; ring
      calc 1 + ∑ u₁ : Fin kU₁, negPLogP (P₁.pmf u₁) - ∑ u₁ : Fin kU₁, ∑ x₂ : Bool, negPLogP (PX2U1.pmf (x₂, u₁))
          = ∑ u₁ : Fin kU₁, (P₁.pmf u₁ + negPLogP (P₁.pmf u₁) - ∑ x₂ : Bool, negPLogP (PX2U1.pmf (x₂, u₁))) := by
            rw [hsum1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = ∑ u₁ : Fin kU₁, P₁.pmf u₁ * phiBits (ρ * a u₁) := Finset.sum_congr rfl fun u₁ _ => hterm u₁
    -- Data processing: `I(U₁; U₂) ≤ I(X₂; U₁)` (since `U₂ - X₂ - U₁`, i.e., `I(U₁; U₂ | X₂) = 0`)
    have hIu_le1 : mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2))) ≤ ρ ^ 2 * mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) := by
      have hdp : mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2))) ≤ mutualInfo (Q.map (fun t => (t.2.1, t.2.2.1))) := by
        -- `I(X₂; U₁) - I(U₁; U₂) = I(U₁; X₂ | U₂) - I(U₁; U₂ | X₂) = I(U₁; X₂ | U₂) ≥ 0` since `I(U₂; (X₁, U₁) | X₂) = 0`!
        have hmk2_u1 : condMutualInfo (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) = 0 := by
          have hge := condMutualInfo_nonneg (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1)))
          let T := Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))
          have hTnn := condMutualInfo_nonneg T
          have hdiff : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
              condMutualInfo (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) = condMutualInfo T := by
            unfold condMutualInfo T; dsimp only; simp only [map_comp_eq]
            let e1 : (Fin kU₂ × Fin kU₁ × Bool) ≃ (Fin kU₂ × (Fin kU₁ × Bool)) :=
              ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2), fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
            let e2 : ((Bool × Fin kU₁) × Bool) ≃ (Bool × (Fin kU₁ × Bool)) :=
              ⟨fun t => (t.1.1, (t.1.2, t.2)), fun t => ((t.1, t.2.1), t.2.2), fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
            let e3 : (Fin kU₂ × (Bool × Fin kU₁) × Bool) ≃ (Fin kU₂ × Bool × (Fin kU₁ × Bool)) :=
              ⟨fun t => (t.1, t.2.1.1, (t.2.1.2, t.2.2)), fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2), fun ⟨_, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, ⟨_, _⟩⟩ => rfl⟩
            have h1e : shannonEntropy (Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) = shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) := by
              have : Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1))) = (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))).map e1 := by rw [map_comp_eq]; rfl
              rw [this, shannonEntropy_map_equiv e1]
            have h2e : shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) = shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) := by
              have : Q.map (fun t => (t.1, (t.2.2.1, t.2.1))) = (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))).map e2 := by rw [map_comp_eq]; rfl
              rw [this, shannonEntropy_map_equiv e2]
            have h3e : shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) = shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
              have : Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1))) = (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))).map e3 := by rw [map_comp_eq]; rfl
              rw [this, shannonEntropy_map_equiv e3]
            change shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) + shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) -
                shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) - shannonEntropy (Q.map (fun t => t.2.1)) -
              (shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) + shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1))) -
                shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) - shannonEntropy (Q.map (fun t => t.2.1))) =
              shannonEntropy (Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) + shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) -
                shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) - shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1)))
            rw [h1e, h2e, h3e]; ring
          linarith
        have hcmi := condMutualInfo_nonneg (Q.map (fun t => (t.2.2.1, t.2.1, t.2.2.2)))
        unfold condMutualInfo at hmk2_u1 hcmi; unfold mutualInfo; dsimp only at hmk2_u1 hcmi ⊢
        simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq, Function.comp_def] at hmk2_u1 hcmi ⊢
        have e1 : shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1))) = shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.1))) := by
          have : Q.map (fun t => (t.2.2.1, t.2.1)) = (Q.map (fun t => (t.2.1, t.2.2.1))).map (Equiv.prodComm _ _) := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
        have e2 : shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1, t.2.2.2))) = shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) := by
          let e : (Fin kU₂ × Fin kU₁ × Bool) ≃ (Fin kU₁ × Bool × Fin kU₂) :=
            ⟨fun t => (t.2.1, t.2.2, t.1), fun s => (s.2.2, s.1, s.2.1), fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
          have : Q.map (fun t => (t.2.2.1, t.2.1, t.2.2.2)) = (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))).map e := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e]
        have e3 : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2))) = shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) := by
          have : Q.map (fun t => (t.2.1, t.2.2.2)) = (Q.map (fun t => (t.2.2.2, t.2.1))).map (Equiv.prodComm _ _) := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
        rw [e2, e3] at hcmi
        rw [e1] at hmk2_u1
        linarith
      rw [hI_X2_U1] at hdp
      rw [hI1, Finset.mul_sum]
      exact le_trans hdp (Finset.sum_le_sum fun u₁ _ => by
        rw [← mul_assoc, mul_comm (ρ ^ 2), mul_assoc]
        exact mul_le_mul_of_nonneg_left (phiBits_scale_le hρ0.le hρ1.le
          (btPosteriorA_mem_Icc Q u₁).1 (btPosteriorA_mem_Icc Q u₁).2) (P₁.nonneg u₁))
    -- Symmetrically `I(U₁; U₂) ≤ ρ² I(X₂; U₂)`:
    have hIu_le2 : mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2))) ≤ ρ ^ 2 * mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) := by
      -- Same argument via `I(U₁; U₂) ≤ I(X₁; U₂) = E[φ(ρ B)] ≤ ρ² E[φ(B)]` (using swapped `Q`)!
      let Qs : ProbDist (Bool × Bool × Fin kU₂ × Fin kU₁) := Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))
      have hmarg_s : Qs.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
        dsimp only [Qs]; rw [map_comp_eq]
        have : Q.map (fun t => (t.2.1, t.1)) = (dsbsDist p hp0.le (by linarith)).map Prod.swap := by rw [← hmarg, map_comp_eq]; rfl
        change Q.map (fun t => (t.2.1, t.1)) = dsbsDist p hp0.le (by linarith)
        rw [this]
        refine probDist_ext fun ⟨x₁, x₂⟩ => by cases x₁ <;> cases x₂ <;> simp [ProbDist.map, Fintype.sum_prod_type, Fintype.sum_bool, dsbsDist]
      have hmk1_s : condMutualInfo (Qs.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 := by
        dsimp only [Qs]; rw [map_comp_eq]; exact hmk2
      have hmk2_s : condMutualInfo (Qs.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 := by
        dsimp only [Qs]; rw [map_comp_eq]; exact hmk1
      -- Actually `I(U₁; U₂) = E_⊗[ψ(ρ A B)]` — wait, we can just apply `I(U₂; U₁) ≤ I(X₁; U₂)` directly!
      have hdp : mutualInfo (Qs.map (fun t => (t.2.2.1, t.2.2.2))) ≤ mutualInfo (Qs.map (fun t => (t.2.1, t.2.2.1))) := by
        have hmk2_u1 : condMutualInfo (Qs.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) = 0 := by
          have hge := condMutualInfo_nonneg (Qs.map (fun t => (t.2.2.2, t.2.2.1, t.2.1)))
          let T := Qs.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))
          have hTnn := condMutualInfo_nonneg T
          have hdiff : condMutualInfo (Qs.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
              condMutualInfo (Qs.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) = condMutualInfo T := by
            unfold condMutualInfo T; dsimp only; simp only [map_comp_eq]
            let e1 : (Fin kU₁ × Fin kU₂ × Bool) ≃ (Fin kU₁ × (Fin kU₂ × Bool)) :=
              ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2), fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
            let e2 : ((Bool × Fin kU₂) × Bool) ≃ (Bool × (Fin kU₂ × Bool)) :=
              ⟨fun t => (t.1.1, (t.1.2, t.2)), fun t => ((t.1, t.2.1), t.2.2), fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
            let e3 : (Fin kU₁ × (Bool × Fin kU₂) × Bool) ≃ (Fin kU₁ × Bool × (Fin kU₂ × Bool)) :=
              ⟨fun t => (t.1, t.2.1.1, (t.2.1.2, t.2.2)), fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2), fun ⟨_, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, ⟨_, _⟩⟩ => rfl⟩
            have h1e : shannonEntropy (Qs.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) = shannonEntropy (Qs.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) := by
              have : Qs.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1))) = (Qs.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))).map e1 := by dsimp only [Qs]; rw [map_comp_eq, map_comp_eq]; rfl
              rw [this, shannonEntropy_map_equiv e1]
            have h2e : shannonEntropy (Qs.map (fun t => (t.1, (t.2.2.1, t.2.1)))) = shannonEntropy (Qs.map (fun t => ((t.1, t.2.2.1), t.2.1))) := by
              have : Qs.map (fun t => (t.1, (t.2.2.1, t.2.1))) = (Qs.map (fun t => ((t.1, t.2.2.1), t.2.1))).map e2 := by dsimp only [Qs]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
              rw [this, shannonEntropy_map_equiv e2]
            have h3e : shannonEntropy (Qs.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) = shannonEntropy (Qs.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
              have : Qs.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1))) = (Qs.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))).map e3 := by dsimp only [Qs]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
              rw [this, shannonEntropy_map_equiv e3]
            change shannonEntropy (Qs.map (fun t => (t.2.2.2, t.2.1))) + shannonEntropy (Qs.map (fun t => ((t.1, t.2.2.1), t.2.1))) -
                shannonEntropy (Qs.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) - shannonEntropy (Qs.map (fun t => t.2.1)) -
              (shannonEntropy (Qs.map (fun t => (t.2.2.2, t.2.1))) + shannonEntropy (Qs.map (fun t => (t.2.2.1, t.2.1))) -
                shannonEntropy (Qs.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) - shannonEntropy (Qs.map (fun t => t.2.1))) =
              shannonEntropy (Qs.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) + shannonEntropy (Qs.map (fun t => (t.1, (t.2.2.1, t.2.1)))) -
                shannonEntropy (Qs.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) - shannonEntropy (Qs.map (fun t => (t.2.2.1, t.2.1)))
            rw [h1e, h2e, h3e]; ring
          linarith
        have hcmi := condMutualInfo_nonneg (Qs.map (fun t => (t.2.2.1, t.2.1, t.2.2.2)))
        unfold condMutualInfo at hmk2_u1 hcmi; unfold mutualInfo; dsimp only at hmk2_u1 hcmi ⊢
        simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq, Function.comp_def] at hmk2_u1 hcmi ⊢
        have e1 : shannonEntropy (Qs.map (fun t => (t.2.2.1, t.2.1))) = shannonEntropy (Qs.map (fun t => (t.2.1, t.2.2.1))) := by
          have : Qs.map (fun t => (t.2.2.1, t.2.1)) = (Qs.map (fun t => (t.2.1, t.2.2.1))).map (Equiv.prodComm _ _) := by dsimp only [Qs]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
        have e2 : shannonEntropy (Qs.map (fun t => (t.2.2.1, t.2.1, t.2.2.2))) = shannonEntropy (Qs.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) := by
          let e : (Fin kU₁ × Fin kU₂ × Bool) ≃ (Fin kU₂ × Bool × Fin kU₁) :=
            ⟨fun t => (t.2.1, t.2.2, t.1), fun s => (s.2.2, s.1, s.2.1), fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
          have : Qs.map (fun t => (t.2.2.1, t.2.1, t.2.2.2)) = (Qs.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))).map e := by dsimp only [Qs]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e]
        have e3 : shannonEntropy (Qs.map (fun t => (t.2.1, t.2.2.2))) = shannonEntropy (Qs.map (fun t => (t.2.2.2, t.2.1))) := by
          have : Qs.map (fun t => (t.2.1, t.2.2.2)) = (Qs.map (fun t => (t.2.2.2, t.2.1))).map (Equiv.prodComm _ _) := by dsimp only [Qs]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
        rw [e2, e3] at hcmi
        rw [e1] at hmk2_u1
        linarith
      have hmi_swap : mutualInfo (Qs.map (fun t => (t.2.2.1, t.2.2.2))) = mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2))) := by
        dsimp only [Qs]; rw [map_comp_eq]
        have : Q.map (fun t => (t.2.2.2, t.2.2.1)) = (Q.map (fun t => (t.2.2.1, t.2.2.2))).map Prod.swap := by rw [map_comp_eq]; rfl
        change mutualInfo (Q.map (fun t => (t.2.2.2, t.2.2.1))) = mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2)))
        rw [this, mutualInfo_swap]
      have hI_X1_U2 : mutualInfo (Qs.map (fun t => (t.2.1, t.2.2.1))) = ∑ u₂ : Fin kU₂, P₂.pmf u₂ * phiBits (ρ * b u₂) := by
        -- Same calculation as `hI_X2_U1` on `Qs`!
        have hU1s : margU₁ Qs = P₂ := by unfold margU₁ P₂ margU₂; dsimp only [Qs]; rw [map_comp_eq]; rfl
        have haQs : ∀ u₂, btPosteriorA Qs u₂ = b u₂ := fun u₂ => by
          unfold btPosteriorA b btPosteriorB; rw [hU1s]
          have : Qs.map (fun t => (t.1, t.2.2.1)) = Q.map (fun t => (t.2.1, t.2.2.2)) := by dsimp only [Qs]; rw [map_comp_eq]; rfl
          rw [this]
        have hpmf : ∀ (x₂ : Bool) (u₂ : Fin kU₂), (Qs.map (fun t => (t.2.1, t.2.2.1))).pmf (x₂, u₂) =
            P₂.pmf u₂ * (1 + ρ * b u₂ * boolSign x₂) / 2 := by
          intro x₂ u₂; classical
          have hsum_pmf : (Qs.map (fun t => (t.2.1, t.2.2.1))).pmf (x₂, u₂) =
              ∑ x₁ : Bool, ∑ u₁ : Fin kU₁, Qs.pmf (x₁, x₂, u₂, u₁) := by
            unfold ProbDist.map; dsimp only; simp only [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_eq_single x₂]
            · rw [Finset.sum_eq_single u₂]
              · refine Finset.sum_congr rfl fun u₁ _ => by simp
              · intro v₂ _ hv₂; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₂]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_pmf]
          simp_rw [bt_joint_pmf_sign_factor hp0.le (by linarith) Qs hmarg_s hmk1_s hmk2_s, hU1s, haQs]
          have hsum_u1 : ∀ x₁ : Bool, ∑ u₁ : Fin kU₁, P₂.pmf u₂ * (margU₂ Qs).pmf u₁ *
              ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + b u₂ * boolSign x₁) *
              (1 + btPosteriorB Qs u₁ * boolSign x₂) =
              P₂.pmf u₂ * ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + b u₂ * boolSign x₁) := by
            intro x₁
            have h1 : ∀ u₁ : Fin kU₁, P₂.pmf u₂ * (margU₂ Qs).pmf u₁ *
                ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + b u₂ * boolSign x₁) *
                (1 + btPosteriorB Qs u₁ * boolSign x₂) =
                (P₂.pmf u₂ * ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + b u₂ * boolSign x₁)) *
                ((margU₂ Qs).pmf u₁ + boolSign x₂ * ((margU₂ Qs).pmf u₁ * btPosteriorB Qs u₁)) := fun _ => by ring
            simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, (margU₂ Qs).sum_one]
            rw [btPosteriorB_mean_zero hp0.le (by linarith) Qs hmarg_s, mul_zero, add_zero, mul_one]
          change ∑ x₁ : Bool, ∑ u₁ : Fin kU₁, P₂.pmf u₂ * (margU₂ Qs).pmf u₁ * ((1 + ρ * boolSign x₁ * boolSign x₂) / 4) * (1 + b u₂ * boolSign x₁) * (1 + btPosteriorB Qs u₁ * boolSign x₂) = _
          simp_rw [hsum_u1, Fintype.sum_bool, boolSign]
          cases x₂ <;> simp [boolSign] <;> ring
        set PX := Qs.map (fun t => (t.2.1, t.2.2.1))
        have hfst : PX.fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
          refine probDist_ext fun x₂ => ?_
          have : PX.fst = (dsbsDist p hp0.le (by linarith)).snd := by
            dsimp only [PX, Qs]; rw [← map_fst_eq_fst, map_comp_eq, map_comp_eq, ← map_snd_eq_snd, ← hmarg_s]; dsimp only [Qs]; rw [map_comp_eq, map_comp_eq]; rfl
          rw [this]; cases x₂ <;> simp [ProbDist.snd, dsbsDist, ProbDist.bernoulli] <;> ring
        have hsnd : PX.snd = P₂ := by rw [← map_snd_eq_snd, map_comp_eq, ← hU1s]; rfl
        unfold mutualInfo; rw [hfst, shannonEntropy_bernoulli, binaryEntropy_half, hsnd]
        have hsum1 : (1 : ℝ) = ∑ u₂ : Fin kU₂, P₂.pmf u₂ := P₂.sum_one.symm
        unfold shannonEntropy; rw [Fintype.sum_prod_type_right]
        have hterm : ∀ u₂ : Fin kU₂,
            P₂.pmf u₂ + negPLogP (P₂.pmf u₂) - ∑ x₂ : Bool, negPLogP (PX.pmf (x₂, u₂)) =
            P₂.pmf u₂ * phiBits (ρ * b u₂) := by
          intro u₂
          set q := P₂.pmf u₂
          have hq_nn : 0 ≤ q := P₂.nonneg u₂
          have hb := btPosteriorB_mem_Icc Q u₂
          have hscale : ∀ r : ℝ, 0 ≤ r → negPLogP (q * r) = q * negPLogP r + r * negPLogP q := by
            intro r hr
            rcases hq_nn.eq_or_lt with hq0 | hqpos; · rw [← hq0]; simp [negPLogP]
            rcases hr.eq_or_lt with hr0 | hrpos; · rw [← hr0]; simp [negPLogP]
            have hqr := mul_pos hqpos hrpos
            simp only [negPLogP, not_le.mpr hqr, not_le.mpr hqpos, not_le.mpr hrpos, ↓reduceIte, log2]
            rw [Real.log_mul hqpos.ne' hrpos.ne']; ring
          rw [Fintype.sum_bool]
          have hf : PX.pmf (false, u₂) = q * ((1 + ρ * b u₂) / 2) := by rw [hpmf]; simp [boolSign, q]; ring
          have ht : PX.pmf (true, u₂) = q * ((1 - ρ * b u₂) / 2) := by rw [hpmf]; simp [boolSign, q]; ring
          rw [hf, ht, hscale ((1 + ρ * b u₂) / 2) (by nlinarith [hb.1, hb.2]),
              hscale ((1 - ρ * b u₂) / 2) (by nlinarith [hb.1, hb.2])]
          unfold phiBits binaryEntropy
          rw [show 1 - (1 + ρ * b u₂) / 2 = (1 - ρ * b u₂) / 2 by ring]; ring
        calc 1 + ∑ u₂ : Fin kU₂, negPLogP (P₂.pmf u₂) - ∑ u₂ : Fin kU₂, ∑ x₂ : Bool, negPLogP (PX.pmf (x₂, u₂))
            = ∑ u₂ : Fin kU₂, (P₂.pmf u₂ + negPLogP (P₂.pmf u₂) - ∑ x₂ : Bool, negPLogP (PX.pmf (x₂, u₂))) := by
              rw [hsum1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = ∑ u₂ : Fin kU₂, P₂.pmf u₂ * phiBits (ρ * b u₂) := Finset.sum_congr rfl fun u₂ _ => hterm u₂
      rw [hmi_swap, hI_X1_U2] at hdp
      rw [hI2, Finset.mul_sum]
      exact le_trans hdp (Finset.sum_le_sum fun u₂ _ => by
        rw [← mul_assoc, mul_comm (ρ ^ 2), mul_assoc]
        exact mul_le_mul_of_nonneg_left (phiBits_scale_le hρ0.le hρ1.le
          (btPosteriorB_mem_Icc Q u₂).1 (btPosteriorB_mem_Icc Q u₂).2) (P₂.nonneg u₂))
    -- 2. `S2 ≤ τ / c`
    have hI1_ge : (∑ u₁ : Fin kU₁, P₁.pmf u₁ * a u₁ ^ 2) / (2 * Real.log 2) ≤ mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) := by
      rw [hI1, Finset.sum_div]
      refine Finset.sum_le_sum fun u₁ _ => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (phiBits_ge_sq_div (btPosteriorA_mem_Icc Q u₁).1 (btPosteriorA_mem_Icc Q u₁).2) (P₁.nonneg u₁)
    have hI2_ge : (∑ u₂ : Fin kU₂, P₂.pmf u₂ * b u₂ ^ 2) / (2 * Real.log 2) ≤ mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) := by
      rw [hI2, Finset.sum_div]
      refine Finset.sum_le_sum fun u₂ _ => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (phiBits_ge_sq_div (btPosteriorB_mem_Icc Q u₂).1 (btPosteriorB_mem_Icc Q u₂).2) (P₂.nonneg u₂)
    have hS0_eq : S₀ = mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) +
        mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) -
        mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2))) := by
      dsimp only [S₀]; rw [hIall, hI1, hI2, hIu]
    have hS2_le_c : S2 ≤ τ / c := by
      have h1 : c * (mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) + mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2)))) ≤ S₀ := by
        dsimp only [c]; linarith
      have h2 : S2 / (2 * Real.log 2) ≤ mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) + mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) := by
        dsimp only [S2]; rw [add_div]; linarith
      rw [le_div_iff₀ hc_pos]; dsimp only [τ]
      have h3 := mul_le_mul_of_nonneg_left h2 hc_pos.le
      have h4 := mul_le_mul_of_nonneg_left (le_trans h3 h1) (by positivity : 0 ≤ 2 * Real.log 2)
      have h5 : 2 * Real.log 2 * (c * (S2 / (2 * Real.log 2))) = S2 * c := by field_simp [hlog2.ne']
      linarith
    -- 3. `(ln 2) I(U₁; U₂) ≤ (ρ² / 4) S2²`, hence `S2 ≤ τ + η τ²`
    have hIu_ub : Real.log 2 * mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2))) ≤ (ρ ^ 2 / 4) * S2 ^ 2 := by
      rw [hIu, Finset.mul_sum]
      calc ∑ u₁ : Fin kU₁, Real.log 2 * ∑ u₂ : Fin kU₂, P₁.pmf u₁ * P₂.pmf u₂ * psiBits (ρ * a u₁ * b u₂)
          ≤ ∑ u₁ : Fin kU₁, ∑ u₂ : Fin kU₂, P₁.pmf u₁ * P₂.pmf u₂ * (ρ * a u₁ * b u₂ + (ρ * a u₁ * b u₂) ^ 2) := by
            refine Finset.sum_le_sum fun u₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun u₂ _ => ?_
            have hmul : Real.log 2 * (P₁.pmf u₁ * P₂.pmf u₂ * psiBits (ρ * a u₁ * b u₂)) =
                P₁.pmf u₁ * P₂.pmf u₂ * psiNats (ρ * a u₁ * b u₂) := by
              rw [← psiBits_mul_log_two]; ring
            rw [hmul]
            have hx : -1 ≤ ρ * a u₁ * b u₂ := by
              have ha := btPosteriorA_mem_Icc Q u₁; have hb := btPosteriorB_mem_Icc Q u₂
              have h1 : |ρ * a u₁ * b u₂| ≤ 1 := by
                rw [abs_mul, abs_mul, abs_of_pos hρ0]
                have ha1 : |a u₁| ≤ 1 := abs_le.mpr ha; have hb1 : |b u₂| ≤ 1 := abs_le.mpr hb
                have hρa : ρ * |a u₁| ≤ 1 := by nlinarith [abs_nonneg (a u₁)]
                nlinarith [abs_nonneg (a u₁), abs_nonneg (b u₂)]
              exact (abs_le.mp h1).1
            exact mul_le_mul_of_nonneg_left (psiNats_le_add_sq hx) (mul_nonneg (P₁.nonneg u₁) (P₂.nonneg u₂))
        _ = ρ ^ 2 * (∑ u₁ : Fin kU₁, P₁.pmf u₁ * a u₁ ^ 2) * (∑ u₂ : Fin kU₂, P₂.pmf u₂ * b u₂ ^ 2) := by
            have h1 : ∀ u₁ u₂, P₁.pmf u₁ * P₂.pmf u₂ * (ρ * a u₁ * b u₂ + (ρ * a u₁ * b u₂) ^ 2) =
                ρ * (P₁.pmf u₁ * a u₁) * (P₂.pmf u₂ * b u₂) +
                ρ ^ 2 * (P₁.pmf u₁ * a u₁ ^ 2) * (P₂.pmf u₂ * b u₂ ^ 2) := fun _ _ => by ring
            have hb0 : ∑ u₂ : Fin kU₂, P₂.pmf u₂ * b u₂ = 0 := btPosteriorB_mean_zero hp0.le (by linarith) Q hmarg
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hb0, mul_zero, Finset.sum_const_zero,
              zero_add, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (ρ ^ 2 / 4) * S2 ^ 2 := by
            dsimp only [S2]
            nlinarith [sq_nonneg ((∑ u₁ : Fin kU₁, P₁.pmf u₁ * a u₁ ^ 2) - (∑ u₂ : Fin kU₂, P₂.pmf u₂ * b u₂ ^ 2)), sq_nonneg ρ]
    have hS2_le : S2 ≤ τ + η * τ ^ 2 := by
      have h1 : S2 - (ρ ^ 2 / 2) * S2 ^ 2 ≤ τ := by
        dsimp only [τ]; rw [hS0_eq]
        have hI12 : S2 ≤ 2 * Real.log 2 * (mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) +
            mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2)))) := by
          have := mul_le_mul_of_nonneg_left (add_le_add hI1_ge hI2_ge) (by positivity : 0 ≤ 2 * Real.log 2)
          have heq : 2 * Real.log 2 * ((∑ u₁, P₁.pmf u₁ * a u₁ ^ 2) / (2 * Real.log 2) +
              (∑ u₂, P₂.pmf u₂ * b u₂ ^ 2) / (2 * Real.log 2)) = S2 := by
            dsimp only [S2]; field_simp [hlog2.ne']
          linarith
        linarith
      have hS2_nn : 0 ≤ S2 := add_nonneg
        (Finset.sum_nonneg fun u₁ _ => mul_nonneg (P₁.nonneg u₁) (sq_nonneg _))
        (Finset.sum_nonneg fun u₂ _ => mul_nonneg (P₂.nonneg u₂) (sq_nonneg _))
      have hS2_sq : S2 ^ 2 ≤ (τ / c) ^ 2 := pow_le_pow_left₀ hS2_nn hS2_le_c 2
      have h2 : (ρ ^ 2 / 2) * S2 ^ 2 ≤ η * τ ^ 2 := by
        dsimp only [η]
        have := mul_le_mul_of_nonneg_left hS2_sq (by positivity : 0 ≤ ρ ^ 2 / 2)
        linarith [show ρ ^ 2 / 2 * (τ / c) ^ 2 = ρ ^ 2 / (2 * c ^ 2) * τ ^ 2 by rw [div_pow]; ring]
      linarith
    -- 4. Apply `bt_map_distortion_ge` and `sharp_abs_moment_ineq`!
    have hmap := bt_map_distortion_ge hp0.le (by linarith) Q hmarg hmk1 hmk2 g₁ g₂
    have hF_ge : 2 * (1 - δ₁ - δ₂) ≤ F := by
      have hsum_F : F = (∑ u₁ : Fin kU₁, ∑ u₂ : Fin kU₂, P₁.pmf u₁ * P₂.pmf u₂ * |a u₁ + ρ * b u₂|) +
          (∑ u₁ : Fin kU₁, ∑ u₂ : Fin kU₂, P₁.pmf u₁ * P₂.pmf u₂ * |ρ * a u₁ + b u₂|) := by
        dsimp only [F]; simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsum_F]; linarith [hmap.1, hmap.2]
    have hmom := (sharp_abs_moment_ineq P₁ P₂ a b
      (btPosteriorA_mean_zero hp0.le (by linarith) Q hmarg)
      (btPosteriorB_mean_zero hp0.le (by linarith) Q hmarg) hρ0.le hρ1.le).1
    have hτ_le : τ ≤ 2 * Real.log 2 * (r₁ + r₂) := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hτ_nn : 0 ≤ τ := mul_nonneg (by positivity) (mutualInfo_nonneg _)
    have hmono : τ + η * τ ^ 2 ≤ 2 * Real.log 2 * (r₁ + r₂) + η * (2 * Real.log 2 * (r₁ + r₂)) ^ 2 := by
      have hsq : τ ^ 2 ≤ (2 * Real.log 2 * (r₁ + r₂)) ^ 2 := pow_le_pow_left₀ hτ_nn hτ_le 2
      nlinarith
    exact le_trans hF_ge (le_trans hmom (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_trans hS2_le hmono)) (le_trans (Real.sqrt_nonneg 2) (le_max_left _ _))))
  -- Step 2: Extend to `InBergerTungClosure` via concavity of `√(τ + η τ²)` and Jensen!
  unfold minSumRateBT
  have hne : { s : ℝ | ∃ R₁ R₂ : ℝ,
      InBergerTungClosure (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ (1 / 2 - ε) (1 / 2 - ε) ∧
      s = R₁ + R₂ }.Nonempty := by
    obtain ⟨R₁, R₂, hmem, _⟩ := bsc_quantizers_in_bt hp0.le (by linarith) (D₁ := 1 / 2 - ε) (D₂ := 1 / 2 - ε) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨R₁ + R₂, R₁, R₂, fun δ hδ => ?_, rfl⟩
    exact ⟨1, fun _ => 1, fun _ => R₁, fun _ => R₂, fun _ => 1 / 2 - ε, fun _ => 1 / 2 - ε,
      fun _ => zero_le_one, by simp, fun _ => hmem,
      by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
  refine le_csInf hne ?_
  rintro s ⟨R₁, R₂, hclos, rfl⟩
  -- For every `ζ > 0`, apply Jensen to an approximating convex combination!
  have hquad_ineq : 4 * ε ≤ gRho ρ * Real.sqrt (2 * Real.log 2 * (R₁ + R₂) + η * (2 * Real.log 2 * (R₁ + R₂)) ^ 2) := by
    -- Show `4 ε ≤ g_ρ √(τ + η τ²) + ζ` for every `ζ > 0`
    have hR_nn : 0 ≤ R₁ + R₂ := by
      refine le_of_forall_pos_le_add fun ζ hζ => ?_
      obtain ⟨m, w, r₁, r₂, _, _, hw0, _, hin, hr1, hr2, -, -⟩ := hclos (ζ / 2) (half_pos hζ)
      have h1 : 0 ≤ ∑ i : Fin m, w i * r₁ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).1
      have h2 : 0 ≤ ∑ i : Fin m, w i * r₂ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).2.1
      linarith
    have hcont : Continuous (fun r : ℝ => gRho ρ * Real.sqrt (2 * Real.log 2 * r + η * (2 * Real.log 2 * r) ^ 2)) := by
      fun_prop
    have hlim : Tendsto (fun n : ℕ =>
        4 * (ε - 1 / ((n : ℝ) + 1)) -
        gRho ρ * Real.sqrt (2 * Real.log 2 * (R₁ + R₂ + 2 / ((n : ℝ) + 1)) +
          η * (2 * Real.log 2 * (R₁ + R₂ + 2 / ((n : ℝ) + 1))) ^ 2))
        atTop
        (nhds (4 * ε - gRho ρ * Real.sqrt (2 * Real.log 2 * (R₁ + R₂) + η * (2 * Real.log 2 * (R₁ + R₂)) ^ 2))) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h02 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
        have h2 := h0.const_mul (2 : ℝ); simp only [mul_zero] at h2; exact h2.congr fun n => by ring
      have hL : Tendsto (fun n : ℕ => 4 * (ε - 1 / ((n : ℝ) + 1))) atTop (nhds (4 * ε)) := by
        simpa using (tendsto_const_nhds.sub h0).const_mul (4 : ℝ)
      have hR : Tendsto (fun n : ℕ => R₁ + R₂ + 2 / ((n : ℝ) + 1)) atTop (nhds (R₁ + R₂)) := by
        simpa using tendsto_const_nhds.add h02
      exact hL.sub (hcont.continuousAt.tendsto.comp hR)
    suffices hle : ∀ n : ℕ, 4 * (ε - 1 / ((n : ℝ) + 1)) -
        gRho ρ * Real.sqrt (2 * Real.log 2 * (R₁ + R₂ + 2 / ((n : ℝ) + 1)) +
          η * (2 * Real.log 2 * (R₁ + R₂ + 2 / ((n : ℝ) + 1))) ^ 2) ≤ 0 by
      have := le_of_tendsto hlim (Eventually.of_forall hle)
      linarith
    intro n
    set δ := 1 / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨m, w, r₁, r₂, δ₁, δ₂, hw0, hw1, hin, hr1, hr2, hd1, hd2⟩ := hclos δ hδ_pos
    have hcomp : ∀ i : Fin m, 2 * (1 - δ₁ i - δ₂ i) ≤
        gRho ρ * Real.sqrt (2 * Real.log 2 * (r₁ i + r₂ i) + η * (2 * Real.log 2 * (r₁ i + r₂ i)) ^ 2) := by
      intro i
      obtain ⟨_, _, kU₁, kU₂, Q, g₁, g₂, hmarg, hmk1, hmk2, hgd1, hgd2, _, _, hsum⟩ := hin i
      exact hsingle Q g₁ g₂ (r₁ i) (r₂ i) (δ₁ i) (δ₂ i) hmarg hmk1 hmk2 hgd1 hgd2 hsum
    have havg := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hcomp i) (hw0 i)
    have hlhs : 4 * (ε - δ) ≤ ∑ i : Fin m, w i * (2 * (1 - δ₁ i - δ₂ i)) := by
      have : ∑ i : Fin m, w i * (2 * (1 - δ₁ i - δ₂ i)) =
          2 - 2 * (∑ i : Fin m, w i * δ₁ i) - 2 * (∑ i : Fin m, w i * δ₂ i) := by
        have h1 : ∀ i, w i * (2 * (1 - δ₁ i - δ₂ i)) = 2 * w i - 2 * (w i * δ₁ i) - 2 * (w i * δ₂ i) := fun _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]; ring
      rw [this]; linarith
    have hjens := (concaveOn_sqrt_quad hη_pos.le).le_map_sum (t := Finset.univ) (w := w)
      (p := fun i => 2 * Real.log 2 * (r₁ i + r₂ i)) (fun i _ => hw0 i) hw1
      (fun i _ => mul_nonneg (by positivity) (add_nonneg (hin i).1 (hin i).2.1))
    simp only [smul_eq_mul] at hjens
    have hτ_avg : ∑ i : Fin m, w i * (2 * Real.log 2 * (r₁ i + r₂ i)) ≤ 2 * Real.log 2 * (R₁ + R₂ + 2 * δ) := by
      have h1 : ∑ i : Fin m, w i * (2 * Real.log 2 * (r₁ i + r₂ i)) =
          2 * Real.log 2 * ((∑ i : Fin m, w i * r₁ i) + (∑ i : Fin m, w i * r₂ i)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hτ_nn : 0 ≤ ∑ i : Fin m, w i * (2 * Real.log 2 * (r₁ i + r₂ i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (mul_nonneg (by positivity) (add_nonneg (hin i).1 (hin i).2.1))
    have hmono : Real.sqrt ((∑ i : Fin m, w i * (2 * Real.log 2 * (r₁ i + r₂ i))) +
        η * (∑ i : Fin m, w i * (2 * Real.log 2 * (r₁ i + r₂ i))) ^ 2) ≤
        Real.sqrt (2 * Real.log 2 * (R₁ + R₂ + 2 * δ) + η * (2 * Real.log 2 * (R₁ + R₂ + 2 * δ)) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hsq := pow_le_pow_left₀ hτ_nn hτ_avg 2
      nlinarith
    have hrhs : ∑ i : Fin m, w i * (gRho ρ * Real.sqrt (2 * Real.log 2 * (r₁ i + r₂ i) + η * (2 * Real.log 2 * (r₁ i + r₂ i)) ^ 2)) ≤
        gRho ρ * Real.sqrt (2 * Real.log 2 * (R₁ + R₂ + 2 * δ) + η * (2 * Real.log 2 * (R₁ + R₂ + 2 * δ)) ^ 2) := by
      have h1 : ∑ i : Fin m, w i * (gRho ρ * Real.sqrt (2 * Real.log 2 * (r₁ i + r₂ i) + η * (2 * Real.log 2 * (r₁ i + r₂ i)) ^ 2)) =
          gRho ρ * ∑ i : Fin m, w i * Real.sqrt (2 * Real.log 2 * (r₁ i + r₂ i) + η * (2 * Real.log 2 * (r₁ i + r₂ i)) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (le_trans hjens hmono) (le_trans (Real.sqrt_nonneg 2) (le_max_left _ _))
    rw [show 2 * δ = 2 / ((n : ℝ) + 1) by dsimp only [δ]; ring] at hrhs
    linarith [hlhs, havg, hrhs]
  -- Step 3: Solve the quadratic `16 ε² ≤ 4 κ(ρ) (τ̄ + η τ̄²)` for `R₁ + R₂ = τ̄ / (2 ln 2)`!
  set τbar := 2 * Real.log 2 * (R₁ + R₂)
  have hτ_nn : 0 ≤ τbar := by
    by_contra hlt; push_neg at hlt
    have hR_nn : 0 ≤ R₁ + R₂ := by
      refine le_of_forall_pos_le_add fun ζ hζ => ?_
      obtain ⟨m, w, r₁, r₂, _, _, hw0, _, hin, hr1, hr2, -, -⟩ := hclos (ζ / 2) (half_pos hζ)
      have h1 : 0 ≤ ∑ i : Fin m, w i * r₁ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).1
      have h2 : 0 ≤ ∑ i : Fin m, w i * r₂ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).2.1
      linarith
    have : 0 ≤ τbar := mul_nonneg (by positivity) hR_nn
    linarith
  have hsq : (4 * ε) ^ 2 ≤ (gRho ρ * Real.sqrt (τbar + η * τbar ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hquad_ineq 2
  rw [mul_pow, mul_pow, gRho_sq ρ hρ0.le, Real.sq_sqrt (by nlinarith [sq_nonneg τbar])] at hsq
  -- `(2 η τbar + 1)² = 1 + 4 η (τbar + η τbar²) ≥ 1 + 16 η ε² / κ(ρ)`
  have hcomp_sq : 1 + 16 * η * ε ^ 2 / kappa ρ ≤ (2 * η * τbar + 1) ^ 2 := by
    have h1 : 4 * ε ^ 2 / kappa ρ ≤ τbar + η * τbar ^ 2 := by
      rw [div_le_iff₀ hκ_pos]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * η)
    linarith [show 4 * η * (4 * ε ^ 2 / kappa ρ) = 16 * η * ε ^ 2 / kappa ρ by ring,
      show 4 * η * (τbar + η * τbar ^ 2) + 1 = (2 * η * τbar + 1) ^ 2 by ring]
  have hsqrt := Real.sqrt_le_sqrt hcomp_sq
  rw [Real.sqrt_sq (by nlinarith)] at hsqrt
  rw [div_le_iff₀ (by positivity : 0 < 4 * η * Real.log 2)]
  dsimp only [τbar] at hsqrt
  linarith

/-- **Theorem 5(1)** (Exact leading constant, Eq. (43)):
    `lim_{ε ↓ 0} R_sum^{BT}(1/2 - ε, 1/2 - ε) / ε² = 2 / (κ(ρ) ln 2) = (2 / ln 2) min(2, (1 - p)⁻²)`. -/
theorem lowrate_exact_limit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Tendsto (fun ε => minSumRateBT p hp0.le (by linarith) (1 / 2 - ε) (1 / 2 - ε) / ε ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 / (kappa (rho p) * Real.log 2))) ∧
    2 / (kappa (rho p) * Real.log 2) = (2 / Real.log 2) * min 2 ((1 - p) ^ 2)⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < rho p := by unfold rho; linarith
  have hρ1 : rho p < 1 := by unfold rho; linarith
  have hκ_pos : 0 < kappa (rho p) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hident : 2 / (kappa (rho p) * Real.log 2) = (2 / Real.log 2) * min 2 ((1 - p) ^ 2)⁻¹ := by
    have h1p : (1 + rho p) ^ 2 / 4 = (1 - p) ^ 2 := by unfold rho; ring
    unfold kappa; rw [h1p]
    have h1p_sq : 0 < (1 - p) ^ 2 := sq_pos_of_pos (by linarith)
    rcases le_total (1 / 2 : ℝ) ((1 - p) ^ 2) with h | h
    · rw [max_eq_right h, min_eq_right (by rw [inv_le_comm₀ h1p_sq (by norm_num)]; linarith)]
      field_simp [h1p_sq.ne', hlog2.ne']
    · rw [max_eq_left h, min_eq_left (by rw [le_inv_comm₀ (by norm_num) h1p_sq]; linarith)]
      field_simp [hlog2.ne']
  refine ⟨?_, hident⟩
  -- Sandwich `minSumRateBT / ε²` between `lowrate_finite_bound / ε²` (→ `2/(κ ln 2)`)
  -- and `min(R_BSC, R_TS1) / ε²` (→ `2/(κ ln 2)`)!
  set ρ := rho p
  set c := 1 - ρ ^ 2 / 2
  set η := ρ ^ 2 / (2 * c ^ 2)
  have hc_pos : 0 < c := by dsimp only [c]; nlinarith
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  -- Lower bound limit: `((√(1 + A ε²) - 1) / (4 η ln 2)) / ε² = 4 / (κ ln 2 * (√(1 + A ε²) + 1)) → 2 / (κ ln 2)`!
  have hlb_lim : Tendsto (fun ε : ℝ => ((Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) - 1) / (4 * η * Real.log 2)) / ε ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 / (kappa ρ * Real.log 2))) := by
    have heq : ∀ ε : ℝ, 0 < ε →
        ((Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) - 1) / (4 * η * Real.log 2)) / ε ^ 2 =
        4 / (kappa ρ * Real.log 2 * (Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) + 1)) := by
      intro ε hε
      have hrad : 0 ≤ 1 + 16 * η * ε ^ 2 / kappa ρ := by positivity
      have hden : 0 < Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) + 1 := by positivity
      have hdiff : (Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) - 1) * (Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) + 1) =
          16 * η * ε ^ 2 / kappa ρ := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hrad]; ring
      have h1 : Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) - 1 =
          (16 * η * ε ^ 2 / kappa ρ) / (Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) + 1) :=
        eq_div_of_mul_eq hden.ne' hdiff
      rw [h1]
      field_simp [hη_pos.ne', hlog2.ne', hκ_pos.ne', hε.ne', hden.ne']
      ring
    have hcont : Tendsto (fun ε : ℝ => 4 / (kappa ρ * Real.log 2 * (Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) + 1)))
        (nhdsWithin 0 (Ioi 0)) (nhds (2 / (kappa ρ * Real.log 2))) := by
      have h1 : Tendsto (fun ε : ℝ => 4 / (kappa ρ * Real.log 2 * (Real.sqrt (1 + 16 * η * ε ^ 2 / kappa ρ) + 1)))
          (nhds 0) (nhds (4 / (kappa ρ * Real.log 2 * (Real.sqrt (1 + 16 * η * 0 ^ 2 / kappa ρ) + 1)))) := by
        refine (ContinuousAt.tendsto ?_)
        have hden : kappa ρ * Real.log 2 * (Real.sqrt (1 + 16 * η * (0 : ℝ) ^ 2 / kappa ρ) + 1) ≠ 0 := by
          norm_num; positivity
        fun_prop (disch := exact hden)
      have hval : 4 / (kappa ρ * Real.log 2 * (Real.sqrt (1 + 16 * η * (0 : ℝ) ^ 2 / kappa ρ) + 1)) =
          2 / (kappa ρ * Real.log 2) := by
        norm_num; ring
      rw [hval] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact hcont.congr' (eventually_nhdsWithin_of_forall fun ε hε => (heq ε hε).symm)
  -- Upper bound: `φ(x) / x² → 1 / (2 ln 2)` as `x → 0`!
  have hphi_lim : Tendsto (fun x : ℝ => phiBits x / x ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (1 / (2 * Real.log 2))) := by
    -- Elementary sandwich `x² / (2 ln 2) ≤ φ(x) ≤ x² / (2 (1 - x²) ln 2)` for `x ∈ (0, 1)`!
    -- Wait: `(1 + x) ln(1 + x) + (1 - x) ln(1 - x) ≤ (x + x²) + (-x + x²) = 2 x²`? NO, that gives `x²` (off by 2).
    -- Instead use `ln(1 + x) ≤ x - x²/2 + x³/3`? Even better:
    -- `phiNats x = ∫_0^x artanh(t) dt` or simply `0 ≤ phiNats x - x²/2 ≤ x⁴ / (2 (1 - x²))`!
    -- Check: `d/dt (phiNats t - t²/2) = artanh(t) - t = ∫_0^t u²/(1 - u²) du ≤ t³ / (3 (1 - t²))`!
    -- Or even simpler: `(phiNats x - x²/2)` is bounded by `x³ / (1 - x)` via `ln(1 + x) ≤ x`? No,
    -- `d/dt (t² / (2(1 - t²)) - phiNats t)`? Let's check:
    -- `d/dt (phiNats t) = (ln(1+t) - ln(1-t))/2` and `d/dt (t²/2 + t⁴ / (1 - t²))`:
    -- We ALREADY know `g(t) = (ln(1+t) - ln(1-t))/2 - t` has `g(0) = 0` and `g'(t) = t²/(1 - t²) ≤ t² / (1 - x²)` on `[0, x]`!
    -- So by MVT on `[0, t]`, `g(t) ≤ t * (x² / (1 - x²))`, hence `phiNats x - x²/2 ≤ x * (x * x² / (1 - x²)) = x⁴ / (1 - x²)`!
    have hphi_ub : ∀ x : ℝ, 0 < x → x < 1 → phiBits x ≤ (x ^ 2 / 2 + x ^ 4 / (1 - x ^ 2)) / Real.log 2 := by
      intro x hx0 hx1
      suffices h : phiNats x ≤ x ^ 2 / 2 + x ^ 4 / (1 - x ^ 2) by
        unfold phiNats at h; rw [le_div_iff₀ hlog2]; linarith
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      -- Bound `g(t) = (ln(1+t) - ln(1-t))/2 - t ≤ t * x² / (1 - x²)` on `[0, x]`
      have hg_ub : ∀ t ∈ Icc (0 : ℝ) x, (Real.log (1 + t) - Real.log (1 - t)) / 2 - t ≤ t * (x ^ 2 / (1 - x ^ 2)) := by
        intro t ht
        let h : ℝ → ℝ := fun u => u * (x ^ 2 / (1 - x ^ 2)) - ((Real.log (1 + u) - Real.log (1 - u)) / 2 - u)
        have hh_mono : MonotoneOn h (Icc 0 t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
          · intro u hu
            have h1 : 0 < 1 + u := by linarith [hu.1]
            have h2 : 0 < 1 - u := by linarith [hu.2, ht.2]
            exact ((continuousAt_id.mul continuousAt_const).sub
              (((((continuousAt_const.add continuousAt_id).log h1.ne').sub
              ((continuousAt_const.sub continuousAt_id).log h2.ne')).div_const 2).sub
              continuousAt_id)).continuousWithinAt
          · intro u hu
            rw [interior_Icc] at hu
            have h1 : 0 < 1 + u := by linarith [hu.1]
            have h2 : 0 < 1 - u := by linarith [hu.2, ht.2]
            have ha := ((hasDerivAt_id u).const_add 1).log h1.ne'
            have hb := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h2.ne'
            exact (((hasDerivAt_id u).mul_const (x ^ 2 / (1 - x ^ 2))).sub
              (((ha.sub hb).div_const 2).sub (hasDerivAt_id u))).differentiableAt.differentiableWithinAt
          · intro u hu
            rw [interior_Icc] at hu
            have h1 : 0 < 1 + u := by linarith [hu.1]
            have h2 : 0 < 1 - u := by linarith [hu.2, ht.2]
            have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, ht.2]
            have ha := ((hasDerivAt_id u).const_add 1).log h1.ne'
            have hb := ((hasDerivAt_id u).const_sub 1).log h2.ne'
            have hdh : HasDerivAt h (x ^ 2 / (1 - x ^ 2) - u ^ 2 / (1 - u ^ 2)) u := by
              have hraw := (((hasDerivAt_id u).mul_const (x ^ 2 / (1 - x ^ 2))).sub
                (((ha.sub hb).div_const 2).sub (hasDerivAt_id u)))
              exact hraw.congr_deriv (by simp only [id_eq]; field_simp [h1.ne', h2.ne', h1u2.ne']; ring)
            rw [hdh.deriv, sub_nonneg, div_le_div_iff₀ h1u2 h1x2]
            have hu_le : u ≤ x := le_trans hu.2.le ht.2
            have hu2 : u ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hu.1.le hu_le 2
            nlinarith
        have h0 : h 0 = 0 := by simp [h]
        have := hh_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
        dsimp only [h] at this; linarith
      -- Now `F(t) = t²/2 + t² * x² / (1 - x²) - phiNats t` has `F(0) = 0` and `F'(t) ≥ 0` on `[0, x]`!
      let F : ℝ → ℝ := fun u => u ^ 2 / 2 + u ^ 2 * (x ^ 2 / (1 - x ^ 2)) -
        ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2
      have hF_mono : MonotoneOn F (Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
        · intro u hu
          have h1 : 0 < 1 + u := by linarith [hu.1]
          have h2 : 0 < 1 - u := by linarith [hu.2]
          exact (((continuousAt_id.pow 2 |>.div_const 2).add
            ((continuousAt_id.pow 2).mul continuousAt_const)).sub
            ((((continuousAt_const.add continuousAt_id).mul ((continuousAt_const.add continuousAt_id).log h1.ne')).add
            ((continuousAt_const.sub continuousAt_id).mul ((continuousAt_const.sub continuousAt_id).log h2.ne'))).div_const 2)).continuousWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have h1 : 0 < 1 + u := by linarith [hu.1]
          have h2 : 0 < 1 - u := by linarith [hu.2]
          have ha := (hasDerivAt_id u).const_add 1
          have hb := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
          exact ((((hasDerivAt_pow 2 u).div_const 2).add ((hasDerivAt_pow 2 u).mul_const _)).sub
            (((ha.mul (ha.log h1.ne')).add (hb.mul (hb.log h2.ne'))).div_const 2)).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have h1 : 0 < 1 + u := by linarith [hu.1]
          have h2 : 0 < 1 - u := by linarith [hu.2]
          have ha := (hasDerivAt_id u).const_add 1
          have hb := (hasDerivAt_id u).const_sub 1
          have hdF : HasDerivAt F (u + 2 * u * (x ^ 2 / (1 - x ^ 2)) - (Real.log (1 + u) - Real.log (1 - u)) / 2) u := by
            have hraw := ((((hasDerivAt_pow 2 u).div_const 2).add ((hasDerivAt_pow 2 u).mul_const (x ^ 2 / (1 - x ^ 2)))).sub
              (((ha.mul (ha.log h1.ne')).add (hb.mul (hb.log h2.ne'))).div_const 2))
            exact hraw.congr_deriv (by simp only [id_eq]; norm_num; field_simp [h1.ne', h2.ne']; ring)
          rw [hdF.deriv]
          have hgu := hg_ub u ⟨hu.1.le, hu.2.le⟩
          have hnn : 0 ≤ u * (x ^ 2 / (1 - x ^ 2)) := mul_nonneg hu.1.le (div_nonneg (sq_nonneg x) h1x2.le)
          linarith
      have hF0 : F 0 = 0 := by simp [F]
      have hFx := hF_mono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
      rw [hF0] at hFx
      dsimp only [F] at hFx
      rw [phiNats_eq_half_sum (by linarith) hx1]
      linarith [show x ^ 2 * (x ^ 2 / (1 - x ^ 2)) = x ^ 4 / (1 - x ^ 2) by ring]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun x : ℝ => (1 / 2 + x ^ 2 / (1 - x ^ 2)) / Real.log 2) (nhdsWithin 0 (Ioi 0))
          (nhds (1 / (2 * Real.log 2))) by
        have h1 : Tendsto (fun x : ℝ => (1 / 2 + x ^ 2 / (1 - x ^ 2)) / Real.log 2) (nhds 0)
            (nhds ((1 / 2 + (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2)) / Real.log 2)) := by
          refine ContinuousAt.tendsto ?_
          fun_prop (disch := norm_num)
        have hval : (1 / 2 + (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2)) / Real.log 2 = 1 / (2 * Real.log 2) := by
          norm_num; ring
        rw [hval] at h1; exact h1.mono_left nhdsWithin_le_nhds)
      ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have h1 := phiBits_ge_sq_div (by linarith [hx.1]) hx.2.le
      rw [le_div_iff₀ (sq_pos_of_pos hx.1)]
      linarith [show 1 / (2 * Real.log 2) * x ^ 2 = x ^ 2 / (2 * Real.log 2) by ring]
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have h1 := hphi_ub x hx.1 hx.2
      rw [div_le_iff₀ (sq_pos_of_pos hx.1)]
      have heq : (1 / 2 + x ^ 2 / (1 - x ^ 2)) / Real.log 2 * x ^ 2 = (x ^ 2 / 2 + x ^ 4 / (1 - x ^ 2)) / Real.log 2 := by ring
      linarith
  -- Upper bound on `minSumRateBT`: pick the winning branch (`ρ ≤ ρ_*` vs `ρ > ρ_*`)!
  have hub_lim : ∃ U : ℝ → ℝ,
      (∀ᶠ ε in nhdsWithin 0 (Ioi 0), minSumRateBT p hp0.le (by linarith) (1 / 2 - ε) (1 / 2 - ε) / ε ^ 2 ≤ U ε) ∧
      Tendsto U (nhdsWithin 0 (Ioi 0)) (nhds (2 / (kappa ρ * Real.log 2))) := by
    rcases le_total ρ rhoStar with hle | hge
    · -- Branch 1: symmetric BSC gives `R_sum^{BT} ≤ 2 φ(2 ε) - φ(4 ρ ε²) ≤ 2 φ(2 ε)`!
      refine ⟨fun ε => 2 * phiBits (2 * ε) / ε ^ 2, ?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        have hub := (hires_bt_upper hp0 hp1 (D₁ := 1 / 2 - ε) (D₂ := 1 / 2 - ε) (by linarith [hε.2]) (by linarith [hε.1])
          (by linarith [hε.2]) (by linarith [hε.1])).1
        have hconv_le1 : binaryEntropy (binaryConv (binaryConv p (1 / 2 - ε)) (1 / 2 - ε)) ≤ 1 :=
          binaryEntropy_le_one
            (binaryConv_mem_Icc_half (binaryConv_mem_Icc_half hp0.le hp1.le (by linarith [hε.2]) (by linarith [hε.1])).1
              (binaryConv_mem_Icc_half hp0.le hp1.le (by linarith [hε.2]) (by linarith [hε.1])).2
              (by linarith [hε.2]) (by linarith [hε.1])).1
            (le_trans (binaryConv_mem_Icc_half (binaryConv_mem_Icc_half hp0.le hp1.le (by linarith [hε.2]) (by linarith [hε.1])).1
              (binaryConv_mem_Icc_half hp0.le hp1.le (by linarith [hε.2]) (by linarith [hε.1])).2
              (by linarith [hε.2]) (by linarith [hε.1])).2 (by norm_num))
        have hphi_eq : phiBits (2 * ε) = 1 - binaryEntropy (1 / 2 - ε) := by
          unfold phiBits; rw [show (1 + 2 * ε) / 2 = 1 - (1 / 2 - ε) by ring, ← binaryEntropy_symm]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
        linarith
      · have hkap : kappa ρ = 1 / 2 := by
          unfold kappa; refine max_eq_left ?_
          have h1 : (1 + ρ) ^ 2 ≤ (1 + rhoStar) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          rw [one_add_rhoStar_sq] at h1; linarith
        rw [hkap]
        have hcomp : Tendsto (fun ε : ℝ => phiBits (2 * ε) / (2 * ε) ^ 2) (nhdsWithin 0 (Ioi 0))
            (nhds (1 / (2 * Real.log 2))) :=
          hphi_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using ((continuous_id.const_mul (2 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
            (eventually_nhdsWithin_of_forall fun ε hε => by show 0 < 2 * ε; linarith [Set.mem_Ioi.mp hε]))
        have hmul := hcomp.const_mul (8 : ℝ)
        have heq : (fun ε : ℝ => 8 * (phiBits (2 * ε) / (2 * ε) ^ 2)) = fun ε => 2 * phiBits (2 * ε) / ε ^ 2 := by
          funext ε; ring
        rw [heq] at hmul
        rw [show (8 : ℝ) * (1 / (2 * Real.log 2)) = 2 / (1 / 2 * Real.log 2) by field_simp [hlog2.ne']; ring] at hmul; exact hmul
    · -- Branch 2: one-encoder time-sharing gives `R_sum^{BT} ≤ φ(2 ε / (1 - p))`!
      refine ⟨fun ε => phiBits (2 * ε / (1 - p)) / ε ^ 2, ?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT (show 0 < (1 - p) / 2 by linarith)] with ε hε
        have hD_lo : p / 2 ≤ 1 / 2 - ε := by linarith [hε.2]
        have hD_hi : 1 / 2 - ε ≤ 1 / 2 := by linarith [hε.1]
        have hclos := one_encoder_ts_in_closure hp0 hp1 hD_lo hD_hi
        set q := (2 * (1 / 2 - ε) - p) / (2 * (1 - p))
        have hq_eq : q = 1 / 2 - ε / (1 - p) := by dsimp only [q]; field_simp [(show 1 - p ≠ 0 by linarith)]; ring
        have hphi_eq : phiBits (2 * ε / (1 - p)) = 1 - binaryEntropy q := by
          unfold phiBits; rw [hq_eq, show (1 + 2 * ε / (1 - p)) / 2 = 1 - (1 / 2 - ε / (1 - p)) by ring, ← binaryEntropy_symm]
        have hbdd : BddBelow { s : ℝ | ∃ R₁ R₂ : ℝ,
            InBergerTungClosure (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ (1 / 2 - ε) (1 / 2 - ε) ∧
            s = R₁ + R₂ } := ⟨0, by
          rintro s ⟨R₁, R₂, hcl, rfl⟩
          refine le_of_forall_pos_le_add fun ζ hζ => ?_
          obtain ⟨m, w, r₁, r₂, _, _, hw0, _, hin, hr1, hr2, -, -⟩ := hcl (ζ / 2) (half_pos hζ)
          have h1 : 0 ≤ ∑ i : Fin m, w i * r₁ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).1
          have h2 : 0 ≤ ∑ i : Fin m, w i * r₂ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).2.1
          linarith⟩
        have hle_bt : minSumRateBT p hp0.le (by linarith) (1 / 2 - ε) (1 / 2 - ε) ≤ 1 - binaryEntropy q := by
          unfold minSumRateBT
          calc _ ≤ (1 - binaryEntropy q) / 2 + (1 - binaryEntropy q) / 2 :=
                csInf_le hbdd ⟨_, _, hclos, rfl⟩
            _ = 1 - binaryEntropy q := by ring
        rw [hphi_eq]
        exact div_le_div_of_nonneg_right hle_bt (sq_nonneg ε)
      · have hkap : kappa ρ = (1 - p) ^ 2 := by
          have h1p : (1 + ρ) ^ 2 / 4 = (1 - p) ^ 2 := by unfold ρ rho; ring
          unfold kappa; rw [h1p]; refine max_eq_right ?_
          have h1 : (1 + rhoStar) ^ 2 ≤ (1 + ρ) ^ 2 := pow_le_pow_left₀ (by linarith [rhoStar_pos]) (by linarith) 2
          rw [one_add_rhoStar_sq] at h1; linarith
        rw [hkap]
        have hcomp : Tendsto (fun ε : ℝ => phiBits (2 * ε / (1 - p)) / (2 * ε / (1 - p)) ^ 2)
            (nhdsWithin 0 (Ioi 0)) (nhds (1 / (2 * Real.log 2))) :=
          hphi_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (((continuous_id.const_mul (2 : ℝ)).div_const (1 - p)).continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
            (eventually_nhdsWithin_of_forall fun ε hε => by
              show 0 < 2 * ε / (1 - p); exact div_pos (by linarith [Set.mem_Ioi.mp hε]) (by linarith)))
        have hmul := hcomp.const_mul (4 / (1 - p) ^ 2)
        have heq : (fun ε : ℝ => 4 / (1 - p) ^ 2 * (phiBits (2 * ε / (1 - p)) / (2 * ε / (1 - p)) ^ 2)) =
            fun ε => phiBits (2 * ε / (1 - p)) / ε ^ 2 := by
          funext ε; field_simp [(show 1 - p ≠ 0 by linarith)]; ring
        rw [heq] at hmul
        have h1p_ne : (1 - p) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith : 0 < 1 - p)).ne'
        rw [show 4 / (1 - p) ^ 2 * (1 / (2 * Real.log 2)) = 2 / ((1 - p) ^ 2 * Real.log 2) by field_simp [h1p_ne, hlog2.ne']; ring] at hmul; exact hmul
  obtain ⟨U, hU_le, hU_lim⟩ := hub_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hU_lim ?_ hU_le
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact div_le_div_of_nonneg_right (lowrate_finite_bound hp0 hp1 hε.1 hε.2) (sq_nonneg ε)

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
