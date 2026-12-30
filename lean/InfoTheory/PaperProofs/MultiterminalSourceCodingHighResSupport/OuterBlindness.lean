import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.HiResBT

/-!
# Theorem 3 (`thm:outer-blind`) and Corollary 1 (`cor:hires-dichotomy`):
# Analytical Proof of First-Order Blindness of Classical Outer Bounds

Proves:
1. **Theorem 3(1)** (`centralized_rd_exact`): For `2 D (1 - D) ≤ p`,
   `R_{X₁, X₂}(D, D) = SLB(D, D)` identically.
2. **Theorem 3(2)** (`cw_fano_first_order_blind`): For `D ∈ (0, D₁(p)]`,
   `SLB(D, D) ≤ R_sum^{CW-Fano}(D, D) ≤ SLB(D, D) + 4 (r - r⁻¹)² / ln 2 * D²`.
3. **Theorem 3(3)** (`bt_outer_first_order_blind`): Explicit symmetric 4-ary flag-masked backward
   channel satisfying short Markov chains `U₁ - X₁ - X₂`, `U₂ - X₂ - X₁`, exact distortions
   `D₁ = D₂ = D`, and all three classical BT outer-bound rate constraints, yielding
   `SLB(D, D) ≤ R_sum^{BT-out}(D, D) ≤ SLB(D, D) + 2(2 - p)(r - r⁻¹)/ln 2 * D² + C_p D³`.
4. **Corollary 1** (`hires_dichotomy`): High-resolution first-order dichotomy between
   `R_sum^{BT}` (first-order slope `c_BT(p) > 0`) and all three classical outer bounds (slope `0`).
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Theorem 3(1): Centralized Joint Rate–Distortion Exactness -/

/-- Backward channel realizing `(X₁, X₂) ~ DSBS(p)` as `X_j = X̂_j ⊕ E_j` with
    `(X̂₁, X̂₂) ~ DSBS(p')` and `E₁, E₂ ~ i.i.d. Bern(D)` when `p' ★ D ★ D = p`. -/
noncomputable def centralizedBackwardDist (p' D : ℝ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1) : ProbDist ((Bool × Bool) × (Bool × Bool)) where
  pmf := fun t =>
    (dsbsDist p' hp'0 hp'1).pmf t.2 *
    (if t.1.1 = t.2.1 then 1 - D else D) *
    (if t.1.2 = t.2.2 then 1 - D else D)
  nonneg := fun t => by
    have h1 := (dsbsDist p' hp'0 hp'1).nonneg t.2
    have h2 : 0 ≤ if t.1.1 = t.2.1 then 1 - D else D := by split_ifs <;> linarith
    have h3 : 0 ≤ if t.1.2 = t.2.2 then 1 - D else D := by split_ifs <;> linarith
    exact mul_nonneg (mul_nonneg h1 h2) h3
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ y : Bool × Bool,
        ∑ x : Bool × Bool, (dsbsDist p' hp'0 hp'1).pmf y *
          (if x.1 = y.1 then 1 - D else D) * (if x.2 = y.2 then 1 - D else D) =
        (dsbsDist p' hp'0 hp'1).pmf y := by
      intro ⟨y₁, y₂⟩
      rw [Fintype.sum_prod_type]
      cases y₁ <;> cases y₂ <;> simp [Fintype.sum_bool] <;> ring
    simp_rw [hinner]
    exact (dsbsDist p' hp'0 hp'1).sum_one

/-- **Theorem 3(1)** (`centralized_rd_exact`): For `p ∈ (0, 1/2)` and `D ∈ [0, 1/2]`
    with `2 D (1 - D) ≤ p`, `R_{X₁, X₂}(D, D) = SLB(D, D)`. -/
theorem centralized_rd_exact {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 2) (hq : 2 * D * (1 - D) ≤ p) :
    centralizedRD p hp0.le (by linarith) D D = slb p D D := by
  set q := 2 * D * (1 - D)
  have hq0 : 0 ≤ q := by dsimp only [q]; nlinarith
  have h12q : 0 < 1 - 2 * q := by
    have : q ≤ p := hq
    linarith
  set p' := (p - q) / (1 - 2 * q)
  have hp'0 : 0 ≤ p' := div_nonneg (by linarith) h12q.le
  have hp'le : p' ≤ p := by
    rw [div_le_iff₀ h12q]; nlinarith
  have hp'1 : p' ≤ 1 := by linarith
  have hconv_eq : binaryConv p' q = p := by
    unfold binaryConv
    have h1 : p' * (1 - 2 * q) = p - q := div_mul_cancel₀ _ h12q.ne'
    linarith
  let Q := centralizedBackwardDist p' D hp'0 hp'1 hD0 (by linarith)
  have hQfst : Q.fst = dsbsDist p hp0.le (by linarith) := by
    refine probDist_ext fun ⟨x₁, x₂⟩ => ?_
    unfold ProbDist.fst Q centralizedBackwardDist; dsimp only
    rw [Fintype.sum_prod_type]
    have h1 : (1 - p') * (1 - D) ^ 2 + p' * D * (1 - D) + p' * (1 - D) * D + (1 - p') * D ^ 2 = 1 - p := by
      have : binaryConv p' q = p' * (1 - 2 * D * (1 - D)) + (1 - p') * (2 * D * (1 - D)) := rfl
      linarith
    have h2 : p' * (1 - D) ^ 2 + (1 - p') * D * (1 - D) + (1 - p') * (1 - D) * D + p' * D ^ 2 = p := by
      have : binaryConv p' q = p' * (1 - 2 * D * (1 - D)) + (1 - p') * (2 * D * (1 - D)) := rfl
      linarith
    cases x₁ <;> cases x₂ <;> simp only [Fintype.sum_bool, dsbsDist, ↓reduceIte,
      Bool.true_eq_false, Bool.false_eq_true] <;> linarith
  have hQd1 : ∑ t : (Bool × Bool) × (Bool × Bool), Q.pmf t * binHamming.dist t.1.1 t.2.1 = D := by
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ y : Bool × Bool,
        ∑ x : Bool × Bool, Q.pmf (x, y) * binHamming.dist x.1 y.1 =
          (dsbsDist p' hp'0 hp'1).pmf y * D := by
      intro ⟨y₁, y₂⟩
      rw [Fintype.sum_prod_type]
      cases y₁ <;> cases y₂ <;> simp [Q, centralizedBackwardDist, Fintype.sum_bool, binHamming] <;> ring
    simp_rw [hinner, ← Finset.sum_mul, (dsbsDist p' hp'0 hp'1).sum_one, one_mul]
  have hQd2 : ∑ t : (Bool × Bool) × (Bool × Bool), Q.pmf t * binHamming.dist t.1.2 t.2.2 = D := by
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ y : Bool × Bool,
        ∑ x : Bool × Bool, Q.pmf (x, y) * binHamming.dist x.2 y.2 =
          (dsbsDist p' hp'0 hp'1).pmf y * D := by
      intro ⟨y₁, y₂⟩
      rw [Fintype.sum_prod_type]
      cases y₁ <;> cases y₂ <;> simp [Q, centralizedBackwardDist, Fintype.sum_bool, binHamming] <;> ring
    simp_rw [hinner, ← Finset.sum_mul, (dsbsDist p' hp'0 hp'1).sum_one, one_mul]
  have hQmi : mutualInfo Q = slb p D D := by
    -- `H(X₁, X₂ | X̂₁, X̂₂) = H(E₁, E₂) = 2 h(D)`
    have hQsnd : Q.snd = dsbsDist p' hp'0 hp'1 := by
      refine probDist_ext fun ⟨y₁, y₂⟩ => ?_
      unfold ProbDist.snd Q centralizedBackwardDist; dsimp only
      rw [Fintype.sum_prod_type]
      cases y₁ <;> cases y₂ <;> simp [Fintype.sum_bool] <;> ring
    -- Map `Q` bijectively to `(X̂₁, X̂₂) × (E₁, E₂)` where `E_j = (X_j != X̂_j)`
    let e : ((Bool × Bool) × (Bool × Bool)) ≃ ((Bool × Bool) × (Bool × Bool)) :=
      ⟨fun t => (t.2, (xor t.1.1 t.2.1, xor t.1.2 t.2.2)),
       fun s => ((xor s.2.1 s.1.1, xor s.2.2 s.1.2), s.1),
       fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> rfl,
       fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> rfl⟩
    let B := ProbDist.bernoulli D hD0 (by linarith)
    have hQmap : Q.map e = (dsbsDist p' hp'0 hp'1).prod (B.prod B) := by
      refine probDist_ext fun s => ?_
      classical
      have h1 : (Q.map e).pmf s = Q.pmf (e.symm s) := by
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (e.symm s)]
        · simp
        · intro a _ hne
          have : e a ≠ s := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      rcases s with ⟨⟨y₁, y₂⟩, ⟨e₁, e₂⟩⟩
      cases y₁ <;> cases y₂ <;> cases e₁ <;> cases e₂ <;>
        simp [Q, centralizedBackwardDist, e, ProbDist.prod, B, ProbDist.bernoulli] <;> ring
    have hH_prod : ∀ {α β : Type} [Fintype α] [Fintype β] (P₁ : ProbDist α) (P₂ : ProbDist β),
        shannonEntropy (P₁.prod P₂) = shannonEntropy P₁ + shannonEntropy P₂ := by
      intro α β _ _ P₁ P₂
      have hmi := mutualInfo_prod P₁ P₂
      have hf : (P₁.prod P₂).fst = P₁ := probDist_ext fun a => by
        simp [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, P₂.sum_one]
      have hs : (P₁.prod P₂).snd = P₂ := probDist_ext fun b => by
        simp [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, P₁.sum_one]
      unfold mutualInfo at hmi; rw [hf, hs] at hmi; linarith
    have hHQ : shannonEntropy Q = shannonEntropy (dsbsDist p' hp'0 hp'1) + 2 * binaryEntropy D := by
      rw [← shannonEntropy_map_equiv e Q, hQmap, hH_prod, hH_prod,
          shannonEntropy_bernoulli D hD0 (by linarith)]
      ring
    unfold mutualInfo slb
    rw [hQfst, hQsnd, hHQ, shannonEntropy_dsbs p hp0.le (by linarith)]
    ring
  -- Lower bound: every feasible `Q'` has `mutualInfo Q' ≥ slb p D D`
  have hlb : ∀ r ∈ { r : ℝ | ∃ Q' : ProbDist ((Bool × Bool) × (Bool × Bool)),
      Q'.fst = dsbsDist p hp0.le (by linarith) ∧
      (∑ t : (Bool × Bool) × (Bool × Bool), Q'.pmf t * binHamming.dist t.1.1 t.2.1) ≤ D ∧
      (∑ t : (Bool × Bool) × (Bool × Bool), Q'.pmf t * binHamming.dist t.1.2 t.2.2) ≤ D ∧
      r = mutualInfo Q' }, slb p D D ≤ r := by
    rintro r ⟨Q', hQ'f, hQ'd1, hQ'd2, rfl⟩
    let Q3 : ProbDist (Bool × Bool × (Bool × Bool)) := Q'.map (fun t => (t.1.1, t.1.2, t.2))
    have hmarg3 : Q3.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
      dsimp only [Q3]; rw [map_comp_eq, ← hQ'f, ← map_fst_eq_fst]; rfl
    have hfs := sum_rate_fano_slack_lower hp0.le (by linarith) Q3 hmarg3
    have hmi_eq : Q3.map (fun t => ((t.1, t.2.1), t.2.2)) = Q' := by
      dsimp only [Q3]; rw [map_comp_eq]
      exact probDist_ext fun t => by classical simp [ProbDist.map]
    rw [hmi_eq] at hfs
    have hd1_le : expectedMapErr (Q3.map (fun t => (t.1, t.2.2))) ≤ D := by
      have h := expectedMapErr_le_decoder (Q3.map (fun t => (t.1, t.2.2))) Prod.fst
      have heq : ∑ xu : Bool × (Bool × Bool), (Q3.map (fun t => (t.1, t.2.2))).pmf xu * binHamming.dist xu.1 xu.2.1 =
          ∑ t : (Bool × Bool) × (Bool × Bool), Q'.pmf t * binHamming.dist t.1.1 t.2.1 := by
        dsimp only [Q3]; rw [map_comp_eq, ← sum_pmf_mul_comp]; rfl
      linarith
    have hd2_le : expectedMapErr (Q3.map (fun t => (t.2.1, t.2.2))) ≤ D := by
      have h := expectedMapErr_le_decoder (Q3.map (fun t => (t.2.1, t.2.2))) Prod.snd
      have heq : ∑ xu : Bool × (Bool × Bool), (Q3.map (fun t => (t.2.1, t.2.2))).pmf xu * binHamming.dist xu.1 xu.2.2 =
          ∑ t : (Bool × Bool) × (Bool × Bool), Q'.pmf t * binHamming.dist t.1.2 t.2.2 := by
        dsimp only [Q3]; rw [map_comp_eq, ← sum_pmf_mul_comp]; rfl
      linarith
    have hh1 : binaryEntropy (expectedMapErr (Q3.map (fun t => (t.1, t.2.2)))) ≤ binaryEntropy D :=
      binaryEntropy_strictMonoOn.monotoneOn
        ⟨(expectedMapErr_mem_Icc _).1, (expectedMapErr_mem_Icc _).2⟩ ⟨hD0, hD1⟩ hd1_le
    have hh2 : binaryEntropy (expectedMapErr (Q3.map (fun t => (t.2.1, t.2.2)))) ≤ binaryEntropy D :=
      binaryEntropy_strictMonoOn.monotoneOn
        ⟨(expectedMapErr_mem_Icc _).1, (expectedMapErr_mem_Icc _).2⟩ ⟨hD0, hD1⟩ hd2_le
    unfold slb at hfs ⊢
    linarith [sizeBiasedKL_nonneg (Q3.map (fun t => (t.1, t.2.2))),
      sizeBiasedKL_nonneg (Q3.map (fun t => (t.2.1, t.2.2))), condMutualInfo_nonneg Q3]
  have hmem : slb p D D ∈ { r : ℝ | ∃ Q' : ProbDist ((Bool × Bool) × (Bool × Bool)),
      Q'.fst = dsbsDist p hp0.le (by linarith) ∧
      (∑ t : (Bool × Bool) × (Bool × Bool), Q'.pmf t * binHamming.dist t.1.1 t.2.1) ≤ D ∧
      (∑ t : (Bool × Bool) × (Bool × Bool), Q'.pmf t * binHamming.dist t.1.2 t.2.2) ≤ D ∧
      r = mutualInfo Q' } := ⟨Q, hQfst, hQd1.le, hQd2.le, hQmi.symm⟩
  unfold centralizedRD
  exact le_antisymm (csInf_le ⟨slb p D D, hlb⟩ hmem) (le_csInf ⟨slb p D D, hmem⟩ hlb)

/-! ### 2. Theorem 3(2): Courtade–Weissman Log-Loss + Fano First-Order Blindness -/

/-- Exact 2×2 χ²-divergence bound for symmetric BSC(δ) outputs conditioned on `U₁ ⊕ U₂ = v`:
    `χ²_v ≤ (r - r⁻¹)² δ² (1 - δ)²`. -/
private lemma cw_fano_chiSq_bound {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (πv πv' : ℝ)
    (hprod : πv * πv' = p * (1 - p)) (hsum : πv + πv' = 1) :
    let w00 := (1 - δ) ^ 2 * πv
    let w01 := δ * (1 - δ) * πv'
    let w11 := δ ^ 2 * πv
    let Z := w00 + 2 * w01 + w11
    let r0 := (1 - δ) * ((1 - δ) * πv + δ * πv')
    let r1 := δ * ((1 - δ) * πv' + δ * πv)
    0 < Z → 0 < (1 - δ) * πv + δ * πv' → 0 < (1 - δ) * πv' + δ * πv →
    (if r0 / Z ≤ 0 then 0 else ((w00 / Z - (r0 / Z) ^ 2) ^ 2 / (r0 / Z) ^ 2)) +
    (if r0 / Z ≤ 0 ∨ r1 / Z ≤ 0 then 0 else 2 * ((w01 / Z - (r0 / Z) * (r1 / Z)) ^ 2 / ((r0 / Z) * (r1 / Z)))) +
    (if r1 / Z ≤ 0 then 0 else ((w11 / Z - (r1 / Z) ^ 2) ^ 2 / (r1 / Z) ^ 2)) ≤
      (oddsRatio p - (oddsRatio p)⁻¹) ^ 2 * δ ^ 2 * (1 - δ) ^ 2 := by
  intro w00 w01 w11 Z r0 r1 hZ hA hB
  rcases hδ0.eq_or_lt with rfl | hδpos
  · have hr1 : r1 = 0 := by dsimp only [r1]; ring
    have hr0 : r0 = Z := by dsimp only [r0, Z, w00, w01, w11]; ring
    have hw00 : w00 = Z := by dsimp only [Z, w00, w01, w11]; ring
    simp [hr1, hr0, hw00, div_self hZ.ne']
  have hr0_pos : 0 < r0 := mul_pos (by linarith) hA
  have hr1_pos : 0 < r1 := mul_pos hδpos hB
  have hr0Z : 0 < r0 / Z := div_pos hr0_pos hZ
  have hr1Z : 0 < r1 / Z := div_pos hr1_pos hZ
  rw [if_neg (not_le.mpr hr0Z), if_neg (by push_neg; exact ⟨hr0Z, hr1Z⟩), if_neg (not_le.mpr hr1Z)]
  -- Determinant identity: `w00 * Z - r0² = -(w01 * Z - r0 * r1) = w11 * Z - r1² = w00 * w11 - w01²`
  have hZ_eq : r0 + r1 = Z := by dsimp only [r0, r1, Z, w00, w01, w11]; ring
  have hdet1 : w00 * Z - r0 ^ 2 = w00 * w11 - w01 ^ 2 := by
    dsimp only [Z, r0, w00, w01, w11]; ring
  have hdet2 : w01 * Z - r0 * r1 = -(w00 * w11 - w01 ^ 2) := by
    dsimp only [Z, r0, r1, w00, w01, w11]; ring
  have hdet3 : w11 * Z - r1 ^ 2 = w00 * w11 - w01 ^ 2 := by
    dsimp only [Z, r1, w00, w01, w11]; ring
  have hchi_eq :
      (w00 / Z - (r0 / Z) ^ 2) ^ 2 / (r0 / Z) ^ 2 +
      2 * ((w01 / Z - (r0 / Z) * (r1 / Z)) ^ 2 / ((r0 / Z) * (r1 / Z))) +
      (w11 / Z - (r1 / Z) ^ 2) ^ 2 / (r1 / Z) ^ 2 =
      (w00 * w11 - w01 ^ 2) ^ 2 / (r0 ^ 2 * r1 ^ 2) := by
    have h1 : w00 / Z - (r0 / Z) ^ 2 = (w00 * Z - r0 ^ 2) / Z ^ 2 := by field_simp [hZ.ne']
    have h2 : w01 / Z - (r0 / Z) * (r1 / Z) = (w01 * Z - r0 * r1) / Z ^ 2 := by field_simp [hZ.ne']
    have h3 : w11 / Z - (r1 / Z) ^ 2 = (w11 * Z - r1 ^ 2) / Z ^ 2 := by field_simp [hZ.ne']
    rw [h1, h2, h3, hdet1, hdet2, hdet3]
    field_simp [hZ.ne', hr0_pos.ne', hr1_pos.ne']
    rw [← hZ_eq]; ring
  rw [hchi_eq]
  -- Simplify `(w00 * w11 - w01²)² / (r0² * r1²)`
  have hnum : (w00 * w11 - w01 ^ 2) ^ 2 =
      δ ^ 4 * (1 - δ) ^ 4 * (πv ^ 2 - πv' ^ 2) ^ 2 := by
    dsimp only [w00, w01, w11]; ring
  have hsq_diff : (πv ^ 2 - πv' ^ 2) ^ 2 = (1 - 2 * p) ^ 2 := by
    have h1 : πv ^ 2 - πv' ^ 2 = (πv + πv') * (πv - πv') := by ring
    rw [h1, hsum, one_mul]
    have h2 : (πv - πv') ^ 2 = (πv + πv') ^ 2 - 4 * (πv * πv') := by ring
    rw [h2, hsum, hprod]; ring
  have hden_factor : ((1 - δ) * πv + δ * πv') * ((1 - δ) * πv' + δ * πv) =
      p * (1 - p) + δ * (1 - δ) * (1 - 2 * p) ^ 2 := by
    have h2 : (πv - πv') ^ 2 = (1 - 2 * p) ^ 2 := by
      have : (πv - πv') ^ 2 = (πv + πv') ^ 2 - 4 * (πv * πv') := by ring
      rw [this, hsum, hprod]; ring
    have h3 : ((1 - δ) * πv + δ * πv') * ((1 - δ) * πv' + δ * πv) =
        πv * πv' + δ * (1 - δ) * (πv - πv') ^ 2 := by ring
    rw [h3, hprod, h2]
  have hden_ge : p * (1 - p) ≤ ((1 - δ) * πv + δ * πv') * ((1 - δ) * πv' + δ * πv) := by
    rw [hden_factor]
    nlinarith [sq_nonneg (1 - 2 * p), mul_nonneg hδpos.le (show 0 ≤ 1 - δ by linarith)]
  have hr_eq : oddsRatio p - (oddsRatio p)⁻¹ = (1 - 2 * p) / (p * (1 - p)) := by
    unfold oddsRatio
    have h1p : 1 - p ≠ 0 := by linarith
    field_simp [hp0.ne', h1p]; ring
  rw [hr_eq, hnum, hsq_diff]
  have hden_eq : r0 ^ 2 * r1 ^ 2 =
      δ ^ 2 * (1 - δ) ^ 2 * (((1 - δ) * πv + δ * πv') * ((1 - δ) * πv' + δ * πv)) ^ 2 := by
    dsimp only [r0, r1]; ring
  rw [hden_eq]
  have hden1 : 0 < ((1 - δ) * πv + δ * πv') * ((1 - δ) * πv' + δ * πv) := mul_pos hA hB
  have hden2 : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hsimp : δ ^ 4 * (1 - δ) ^ 4 * (1 - 2 * p) ^ 2 /
      (δ ^ 2 * (1 - δ) ^ 2 * (((1 - δ) * πv + δ * πv') * ((1 - δ) * πv' + δ * πv)) ^ 2) =
      (1 - 2 * p) ^ 2 * δ ^ 2 * (1 - δ) ^ 2 /
        (((1 - δ) * πv + δ * πv') * ((1 - δ) * πv' + δ * πv)) ^ 2 := by
    field_simp [hδpos.ne', (show 1 - δ ≠ 0 by linarith), hden1.ne']
  rw [hsimp, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden2)
    (pow_le_pow_left₀ hden2.le hden_ge 2)

set_option maxHeartbeats 8000000 in
/-- **Theorem 3(2)** (`cw_fano_first_order_blind`): For every `p ∈ (0, 1/2)`, there exists
    `D₁ > 0` such that for all `D ∈ (0, D₁]`,
    `SLB(D, D) ≤ R_sum^{CW-Fano}(D, D) ≤ SLB(D, D) + (4 (r - r⁻¹)² / ln 2) * D²`. -/
theorem cw_fano_first_order_blind {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ D₁ : ℝ, 0 < D₁ ∧ D₁ ≤ 1 / 2 ∧
      ∀ D : ℝ, 0 < D → D ≤ D₁ →
        slb p D D ≤ minSumRateCWFano p hp0.le (by linarith) D D ∧
        minSumRateCWFano p hp0.le (by linarith) D D ≤
          slb p D D + (4 * (oddsRatio p - (oddsRatio p)⁻¹) ^ 2 / Real.log 2) * D ^ 2 := by
  -- Lower bound holds for ALL `D ∈ [0, 1/2]`:
  have hcw_lb : ∀ D : ℝ, 0 ≤ D → D ≤ 1 / 2 →
      ∀ s ∈ { s : ℝ | ∃ R₁ R₂ : ℝ, InCWFanoRegion (dsbsDist p hp0.le (by linarith)) R₁ R₂ D D ∧ s = R₁ + R₂ },
      slb p D D ≤ s := by
    rintro D hD0 hD1 s ⟨R₁, R₂, ⟨_, _, m, w, r₁, r₂, kU₁, kU₂, Q, hw0, hw1, hmarg, _, _,
      hH1, hH2, _, _, hsum, hr1, hr2⟩, rfl⟩
    have hcomp : ∀ i : Fin m, 1 + binaryEntropy p -
        condEntropy ((Q i).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) -
        condEntropy ((Q i).map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) ≤ r₁ i + r₂ i := by
      intro i
      let Q3 := (Q i).map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))
      have hmarg3 : Q3.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
        dsimp only [Q3]; rw [map_comp_eq]; exact hmarg i
      have hdec := sum_rate_exact_decomposition hp0.le (by linarith) Q3 hmarg3
      have hP1 : Q3.map (fun t => (t.1, t.2.2)) = (Q i).map (fun t => (t.1, (t.2.2.1, t.2.2.2))) := by
        dsimp only [Q3]; rw [map_comp_eq]; rfl
      have hP2 : Q3.map (fun t => (t.2.1, t.2.2)) = (Q i).map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))) := by
        dsimp only [Q3]; rw [map_comp_eq]; rfl
      have hmi : Q3.map (fun t => ((t.1, t.2.1), t.2.2)) =
          (Q i).map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) := by
        dsimp only [Q3]; rw [map_comp_eq]; rfl
      rw [hP1, hP2, hmi] at hdec
      linarith [condMutualInfo_nonneg Q3, hsum i]
    have havg := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hcomp i) (hw0 i)
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hw1, one_mul] at havg
    unfold slb
    linarith
  -- Construct symmetric BSC(δ) test channel for any `δ ∈ [0, 1/2]`
  let bscQ : ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 2 → ProbDist (Bool × Bool × Fin 2 × Fin 2) :=
    fun δ hδ0 hδ1 =>
      btFromPosteriorMeans hp0.le (by linarith)
        (ProbDist.uniform (α := Fin 2)) (ProbDist.uniform (α := Fin 2))
        (fun i : Fin 2 => if i = 0 then 1 - 2 * δ else -(1 - 2 * δ))
        (fun i : Fin 2 => if i = 0 then 1 - 2 * δ else -(1 - 2 * δ))
        (fun i => by fin_cases i <;> simp <;> constructor <;> linarith)
        (fun i => by fin_cases i <;> simp <;> constructor <;> linarith)
        (by simp [ProbDist.uniform, Fin.sum_univ_two]; ring)
        (by simp [ProbDist.uniform, Fin.sum_univ_two]; ring)
  -- Function `F(δ) = H(X₁ | U₁, U₂)` for `bscQ δ`
  -- Compute `F(δ)` explicitly: `H(X₁ | U₁, U₂)` is continuous in `δ ∈ [0, 1/2]` with `F(0) = 0`, `F(1/2) = 1`.
  -- Explicitly: conditioned on `U₁ ⊕ U₂ = 0` (prob `1 - q_δ` where `q_δ = p ★ δ ★ δ`),
  -- `P(X₁ ≠ U₁ | U₁ ⊕ U₂ = 0) = δ(1 - δ) p / (1 - q_δ) + δ² (1 - p) / (1 - q_δ) = ...`
  -- Actually `P(X₁ ≠ U₁, U₁ = U₂) = (δ(1-δ) p + δ²(1-p)) / 2`... even simpler:
  -- `F(δ) = (1 - q_δ) * h(r_0(δ)) + q_δ * h(r_1(δ))` where
  -- `r_0(δ) = δ * ((1 - δ) p + δ (1 - p)) / (1 - q_δ)` and `r_1(δ) = δ * ((1 - δ)(1 - p) + δ p) / q_δ`!
  -- Let's define `F(δ) := condEntropy ((bscQ δ ...).map (fun t => (t.1, (t.2.2.1, t.2.2.2))))` directly
  -- and prove `F` is continuous on `[0, 1/2]`!
  let F : ℝ → ℝ := fun δ =>
    if h : 0 ≤ δ ∧ δ ≤ 1 / 2 then
      condEntropy ((bscQ δ h.1 h.2).map (fun t => (t.1, (t.2.2.1, t.2.2.2))))
    else 0
  -- Express `condEntropy` of `bscQ δ` as a finite sum of `negPLogP` of polynomials in `δ`, hence continuous!
  have hF_cont : ContinuousOn F (Icc 0 (1 / 2)) := by
    have hneg_cont : Continuous negPLogP := by
      -- `negPLogP x = Real.negMulLog x / Real.log 2` for `x ≥ 0` and `0` for `x ≤ 0`
      have heq : negPLogP = fun x => Real.negMulLog (max x 0) / Real.log 2 := by
        funext x; unfold negPLogP log2 Real.negMulLog
        by_cases hx : x ≤ 0
        · rw [if_pos hx, max_eq_right hx]; simp
        · push_neg at hx; rw [if_neg (not_le.mpr hx), max_eq_left hx.le]; ring
      rw [heq]
      exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _
    have hcontOn_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ),
        (∀ i ∈ s, ContinuousOn (f i) (Icc 0 (1 / 2))) →
        ContinuousOn (fun x => ∑ i ∈ s, f i x) (Icc 0 (1 / 2)) := by
      intro ι _ s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
          funext x; exact Finset.sum_insert ha
        rw [h1]
        exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    -- Each pmf entry of `(bscQ δ).map ...` is a polynomial in `δ`
    have hpmf_cont : ∀ (x : Bool) (u : Fin 2 × Fin 2),
        ContinuousOn (fun δ => if h : 0 ≤ δ ∧ δ ≤ 1 / 2 then
          ((bscQ δ h.1 h.2).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).pmf (x, u) else 0) (Icc 0 (1 / 2)) := by
      intro x u
      -- Express directly without `if h`:
      let g : ℝ → ℝ := fun δ =>
        ∑ t : Bool × Bool × Fin 2 × Fin 2,
          if (t.1, (t.2.2.1, t.2.2.2)) = (x, u) then
            (dsbsDist p hp0.le (by linarith)).pmf (t.1, t.2.1) *
            ((1 / 2 : ℝ) * (1 + (if t.2.2.1 = 0 then 1 - 2 * δ else -(1 - 2 * δ)) * boolSign t.1)) *
            ((1 / 2 : ℝ) * (1 + (if t.2.2.2 = 0 then 1 - 2 * δ else -(1 - 2 * δ)) * boolSign t.2.1))
          else 0
      have hg_cont : ContinuousOn g (Icc 0 (1 / 2)) := by
        refine hcontOn_sum Finset.univ _ fun t _ => ?_
        by_cases ht : (t.1, (t.2.2.1, t.2.2.2)) = (x, u)
        · simp only [ht, ↓reduceIte]
          have h1 : Continuous (fun δ : ℝ => if t.2.2.1 = 0 then 1 - 2 * δ else -(1 - 2 * δ)) := by
            by_cases h0 : t.2.2.1 = 0 <;> simp only [h0, ↓reduceIte] <;> fun_prop
          have h2 : Continuous (fun δ : ℝ => if t.2.2.2 = 0 then 1 - 2 * δ else -(1 - 2 * δ)) := by
            by_cases h0 : t.2.2.2 = 0 <;> simp only [h0, ↓reduceIte] <;> fun_prop
          exact (by fun_prop : Continuous _).continuousOn
        · simp only [ht, ↓reduceIte]; exact continuousOn_const
      refine hg_cont.congr fun δ hδ => ?_
      rw [dif_pos ⟨hδ.1, hδ.2⟩]
      dsimp only [bscQ, btFromPosteriorMeans, ProbDist.map, ProbDist.uniform, g]
      refine Finset.sum_congr rfl fun t _ => by simp
    have hsnd_cont : ∀ (u : Fin 2 × Fin 2),
        ContinuousOn (fun δ => if h : 0 ≤ δ ∧ δ ≤ 1 / 2 then
          ((bscQ δ h.1 h.2).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).snd.pmf u else 0) (Icc 0 (1 / 2)) := by
      intro u
      have : (fun δ => if h : 0 ≤ δ ∧ δ ≤ 1 / 2 then
          ((bscQ δ h.1 h.2).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).snd.pmf u else 0) =
          fun δ => ∑ x : Bool, if h : 0 ≤ δ ∧ δ ≤ 1 / 2 then
            ((bscQ δ h.1 h.2).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).pmf (x, u) else 0 := by
        funext δ; split_ifs with h <;> simp [ProbDist.snd]
      rw [this]
      exact hcontOn_sum Finset.univ _ fun x _ => hpmf_cont x u
    have hF_eq : ∀ δ ∈ Icc (0 : ℝ) (1 / 2), F δ =
        (∑ xu : Bool × (Fin 2 × Fin 2), negPLogP (if h : 0 ≤ δ ∧ δ ≤ 1 / 2 then
          ((bscQ δ h.1 h.2).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).pmf xu else 0)) -
        (∑ u : Fin 2 × Fin 2, negPLogP (if h : 0 ≤ δ ∧ δ ≤ 1 / 2 then
          ((bscQ δ h.1 h.2).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).snd.pmf u else 0)) := by
      intro δ hδ
      dsimp only [F]; rw [dif_pos ⟨hδ.1, hδ.2⟩]
      unfold condEntropy shannonEntropy
      simp only [hδ.1, hδ.2, and_self, ↓reduceDIte]
    refine ContinuousOn.congr ?_ hF_eq
    exact (hcontOn_sum Finset.univ _ fun xu _ => hneg_cont.comp_continuousOn (hpmf_cont xu.1 xu.2)).sub
      (hcontOn_sum Finset.univ _ fun u _ => hneg_cont.comp_continuousOn (hsnd_cont u))
  -- Boundary values `F(0) = 0` and `F(1/2) = 1`:
  have hF0 : F 0 = 0 := by
    dsimp only [F]; rw [dif_pos ⟨le_rfl, by norm_num⟩]
    rw [condEntropy_eq_expected_binaryEntropy]
    -- At `δ = 0`, `X₁ = (U₁ == 1)` deterministically so `condMapErr = 0`!
    have h0 : ∀ u : Fin 2 × Fin 2,
        ((bscQ 0 le_rfl (by norm_num)).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).snd.pmf u *
          binaryEntropy (condMapErr ((bscQ 0 le_rfl (by norm_num)).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) u) = 0 := by
      intro ⟨u₁, u₂⟩
      set P := (bscQ 0 le_rfl (by norm_num)).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))
      have hmin0 : min (P.pmf (false, (u₁, u₂))) (P.pmf (true, (u₁, u₂))) = 0 := by
        have hzero_pmf : ∀ (x : Bool) (v₁ v₂ : Fin 2),
            (x = true ∧ v₁ = 0) ∨ (x = false ∧ v₁ = 1) → P.pmf (x, (v₁, v₂)) = 0 := by
          intro x v₁ v₂ hxv
          classical dsimp only [P, bscQ, btFromPosteriorMeans, ProbDist.map, ProbDist.uniform]
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases heq : (t.1, (t.2.2.1, t.2.2.2)) = (x, (v₁, v₂))
          · rw [if_pos heq]
            have hx : t.1 = x := congrArg Prod.fst heq
            have hv : t.2.2.1 = v₁ := congrArg (fun p => p.2.1) heq
            rw [hx, hv]
            rcases hxv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [boolSign, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
          · rw [if_neg heq]
        fin_cases u₁ <;> fin_cases u₂
        · have hz := hzero_pmf true 0 0 (Or.inl ⟨rfl, rfl⟩)
          exact (min_eq_right (hz.le.trans (P.nonneg _))).trans hz
        · have hz := hzero_pmf true 0 1 (Or.inl ⟨rfl, rfl⟩)
          exact (min_eq_right (hz.le.trans (P.nonneg _))).trans hz
        · have hz := hzero_pmf false 1 0 (Or.inr ⟨rfl, rfl⟩)
          exact (min_eq_left (hz.le.trans (P.nonneg _))).trans hz
        · have hz := hzero_pmf false 1 1 (Or.inr ⟨rfl, rfl⟩)
          exact (min_eq_left (hz.le.trans (P.nonneg _))).trans hz
      have hc0 : condMapErr P (u₁, u₂) = 0 := by unfold condMapErr; simp [hmin0]
      rw [hc0]; simp [binaryEntropy, negPLogP, log2]
    exact Finset.sum_eq_zero fun u _ => h0 u
  have hFhalf : F (1 / 2) = 1 := by
    dsimp only [F]; rw [dif_pos ⟨by norm_num, le_rfl⟩]
    rw [condEntropy_eq_expected_binaryEntropy]
    set P := (bscQ (1 / 2) (by norm_num) le_rfl).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))
    have hhalf : ∀ u : Fin 2 × Fin 2, P.snd.pmf u * binaryEntropy (condMapErr P u) = P.snd.pmf u := by
      intro ⟨u₁, u₂⟩
      have hpmf : ∀ x : Bool, P.pmf (x, (u₁, u₂)) = 1 / 8 := by
        intro x; classical
        dsimp only [P, bscQ, btFromPosteriorMeans, ProbDist.map, ProbDist.uniform]
        cases x <;> fin_cases u₁ <;> fin_cases u₂ <;>
          simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, dsbsDist, boolSign] <;> ring
      have hsnd : P.snd.pmf (u₁, u₂) = 1 / 4 := by
        unfold ProbDist.snd; simp [Fintype.sum_bool, hpmf]; norm_num
      have hc : condMapErr P (u₁, u₂) = 1 / 2 := by
        unfold condMapErr; rw [hsnd, hpmf, hpmf]; norm_num
      rw [hc, binaryEntropy_half, mul_one]
    simp_rw [hhalf, P.snd.sum_one]
  -- Lower bound `F(δ) ≥ h(δ) - c_BT(p) * δ` (since `H(X₁ | U₁, U₂) ≥ H(X₁ | U₁, X₂) = h(δ) + h(p) - h(p ★ δ)`)
  have hF_lb : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 → binaryEntropy δ - cBT p * δ ≤ F δ := by
    intro δ hδ0 hδ1
    dsimp only [F]; rw [dif_pos ⟨hδ0, hδ1⟩]
    set Q := bscQ δ hδ0 hδ1
    obtain ⟨hmarg, hmk1, hmk2, hU₁, hU₂, haQ, hbQ⟩ := posterior_mean_converse hp0.le (by linarith)
      (ProbDist.uniform (α := Fin 2)) (ProbDist.uniform (α := Fin 2))
      (fun i : Fin 2 => if i = 0 then 1 - 2 * δ else -(1 - 2 * δ))
      (fun i : Fin 2 => if i = 0 then 1 - 2 * δ else -(1 - 2 * δ))
      (fun i => by fin_cases i <;> simp <;> constructor <;> linarith)
      (fun i => by fin_cases i <;> simp <;> constructor <;> linarith)
      (by simp [ProbDist.uniform, Fin.sum_univ_two]; ring)
      (by simp [ProbDist.uniform, Fin.sum_univ_two]; ring)
    -- Data processing: `H(X₁ | U₁, U₂) ≥ H(X₁ | U₁, X₂, U₂) = H(X₁ | U₁, X₂)` (since `U₂ - X₂ - (X₁, U₁)`)
    have h1 : condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) ≤
        condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) := by
      -- `H(X₁ | U₁, U₂) - H(X₁ | U₁, X₂, U₂) = I(X₁; X₂ | U₁, U₂) ≥ 0`
      -- and `H(X₁ | U₁, X₂) - H(X₁ | U₁, X₂, U₂) = I(X₁; U₂ | U₁, X₂) ≤ I(X₁, U₁; U₂ | X₂) = 0`!
      have hge1 : condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1, t.2.2.2)))) ≤
          condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) := by
        let T := Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))
        have hnn := condMutualInfo_nonneg T
        unfold condMutualInfo T at hnn; unfold condEntropy; dsimp only at hnn ⊢
        simp only [← map_snd_eq_snd, map_comp_eq] at hnn ⊢
        let e : (Bool × Bool × (Fin 2 × Fin 2)) ≃ (Bool × (Fin 2 × Bool × Fin 2)) :=
          ⟨fun t => (t.1, (t.2.2.1, t.2.1, t.2.2.2)), fun s => (s.1, s.2.2.1, (s.2.1, s.2.2.2)),
           fun ⟨_, _, ⟨_, _⟩⟩ => rfl, fun ⟨_, ⟨_, _, _⟩⟩ => rfl⟩
        let e2 : (Bool × (Fin 2 × Fin 2)) ≃ (Fin 2 × Bool × Fin 2) :=
          ⟨fun t => (t.2.1, t.1, t.2.2), fun s => (s.2.1, (s.1, s.2.2)),
           fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        have hA : shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1, t.2.2.2)))) =
            shannonEntropy (Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) := by
          have : Q.map (fun t => (t.1, (t.2.2.1, t.2.1, t.2.2.2))) =
              (Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))).map e := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e]
        have hB : shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1, t.2.2.2))) =
            shannonEntropy (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) := by
          have : Q.map (fun t => (t.2.2.1, t.2.1, t.2.2.2)) =
              (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).map e2 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e2]
        change 0 ≤ shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) +
            shannonEntropy (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) -
            shannonEntropy (Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2))) at hnn
        change shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1, t.2.2.2)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1, t.2.2.2))) ≤
          shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2)))
        rw [hA, hB]; linarith
      have heq2 : condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1, t.2.2.2)))) =
          condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) := by
        -- `H(X₁ | U₁, X₂) - H(X₁ | U₁, X₂, U₂) = I(X₁; U₂ | U₁, X₂) = 0` since `I(U₂; (X₁, U₁) | X₂) = 0`!
        let T1 := Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))
        have hT1_nn := condMutualInfo_nonneg T1
        have hT1_le : condMutualInfo T1 ≤ condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
          let T2 := Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))
          have hT2_nn := condMutualInfo_nonneg T2
          have hdiff : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
              condMutualInfo T2 = condMutualInfo T1 := by
            unfold condMutualInfo T1 T2; dsimp only; simp only [map_comp_eq]
            let e1 : (Fin 2 × Fin 2 × Bool) ≃ (Fin 2 × (Fin 2 × Bool)) :=
              ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2),
               fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
            let e2 : ((Bool × Fin 2) × Bool) ≃ (Bool × (Fin 2 × Bool)) :=
              ⟨fun t => (t.1.1, (t.1.2, t.2)), fun t => ((t.1, t.2.1), t.2.2),
               fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
            let e3 : (Fin 2 × (Bool × Fin 2) × Bool) ≃ (Fin 2 × Bool × (Fin 2 × Bool)) :=
              ⟨fun t => (t.1, t.2.1.1, (t.2.1.2, t.2.2)), fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2),
               fun ⟨_, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, ⟨_, _⟩⟩ => rfl⟩
            have h1e : shannonEntropy (Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) =
                shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) := by
              have : Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1))) =
                  (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))).map e1 := by rw [map_comp_eq]; rfl
              rw [this, shannonEntropy_map_equiv e1]
            have h2e : shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) =
                shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) := by
              have : Q.map (fun t => (t.1, (t.2.2.1, t.2.1))) =
                  (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))).map e2 := by rw [map_comp_eq]; rfl
              rw [this, shannonEntropy_map_equiv e2]
            have h3e : shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) =
                shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
              have : Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1))) =
                  (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))).map e3 := by rw [map_comp_eq]; rfl
              rw [this, shannonEntropy_map_equiv e3]
            change shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
                shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) -
                shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
                shannonEntropy (Q.map (fun t => t.2.1)) -
              (shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
                shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1))) -
                shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) -
                shannonEntropy (Q.map (fun t => t.2.1))) =
              shannonEntropy (Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) +
                shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) -
                shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) -
                shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1)))
            rw [h1e, h2e, h3e]; ring
          linarith
        have hT1_zero : condMutualInfo T1 = 0 := by linarith
        unfold condMutualInfo T1 at hT1_zero; unfold condEntropy; dsimp only at hT1_zero ⊢
        simp only [← map_snd_eq_snd, map_comp_eq] at hT1_zero ⊢
        let eA : (Fin 2 × (Fin 2 × Bool)) ≃ (Fin 2 × Bool × Fin 2) :=
          ⟨fun t => (t.2.1, t.2.2, t.1), fun s => (s.2.2, (s.1, s.2.1)),
           fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        let eB : (Fin 2 × Bool × (Fin 2 × Bool)) ≃ (Bool × (Fin 2 × Bool × Fin 2)) :=
          ⟨fun t => (t.2.1, (t.2.2.1, t.2.2.2, t.1)), fun s => (s.2.2.2, s.1, (s.2.1, s.2.2.1)),
           fun ⟨_, _, ⟨_, _⟩⟩ => rfl, fun ⟨_, ⟨_, _, _⟩⟩ => rfl⟩
        have h1 : shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1, t.2.2.2))) =
            shannonEntropy (Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) := by
          have : Q.map (fun t => (t.2.2.1, t.2.1, t.2.2.2)) =
              (Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))).map eA := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv eA]
        have h2 : shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1, t.2.2.2)))) =
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) := by
          have : Q.map (fun t => (t.1, (t.2.2.1, t.2.1, t.2.2.2))) =
              (Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))).map eB := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv eB]
        change shannonEntropy (Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) +
            shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1))) = 0 at hT1_zero
        change shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1, t.2.2.2)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1, t.2.2.2))) =
          shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1)))
        rw [h1, h2]; linarith
      linarith
    -- Compute `H(X₁ | U₁, X₂) = h(δ) + h(p) - h(p ★ δ)` directly via `U₁ - X₁ - X₂`!
    -- `H(X₁, U₁, X₂) = H(X₁, X₂) + H(U₁ | X₁) = 1 + h(p) + h(δ)` and `H(U₁, X₂) = 1 + h(p ★ δ)`!
    have h2 : condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) =
        binaryEntropy δ + binaryEntropy p - binaryEntropy (binaryConv p δ) := by
      -- Use `H(X₁ | U₁, X₂) = H(X₁ | U₁) - I(X₁; X₂ | U₁)`? Even simpler:
      -- `Q` has `U₁ - X₁ - X₂`, so `H(X₁, U₁, X₂) = H(X₁, U₁) + H(X₁, X₂) - H(X₁)`!
      -- We know `H(X₁) = 1`, `H(X₁, X₂) = 1 + h(p)`, `H(X₁, U₁) = 1 + h(δ)`, `H(U₁, X₂) = 1 + h(p ★ δ)`.
      have hH_U1X2 : shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1))) = 1 + binaryEntropy (binaryConv p δ) := by
        let e : (Fin 2 × Bool) ≃ (Bool × Bool) :=
          ⟨fun t => (decide (t.1 = 1), t.2), fun s => (if s.1 then 1 else 0, s.2),
           fun ⟨u, b⟩ => by fin_cases u <;> simp, fun ⟨a, b⟩ => by cases a <;> simp⟩
        have hmap : (Q.map (fun t => (t.2.2.1, t.2.1))).map e =
            dsbsDist (binaryConv p δ) (binaryConv_mem_Icc_half hp0.le hp1.le hδ0 hδ1).1
              (le_trans (binaryConv_mem_Icc_half hp0.le hp1.le hδ0 hδ1).2 (by norm_num)) := by
          refine probDist_ext fun ⟨a, b⟩ => ?_
          classical rw [map_comp_eq]; unfold ProbDist.map; dsimp only [Q, bscQ, btFromPosteriorMeans, e]
          cases a <;> cases b <;>
            simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, ProbDist.uniform,
              dsbsDist, boolSign, binaryConv] <;> ring
        rw [← shannonEntropy_map_equiv e, hmap, shannonEntropy_dsbs]
      have hH_X1U1X2 : shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) =
          1 + binaryEntropy p + binaryEntropy δ := by
        -- Bijection `(X₁, (U₁, X₂)) ≃ ((X₁, X₂), X₁ ⊕ (U₁ == 1))` gives `(DSBS(p)) × Bern(δ)`!
        let e : (Bool × (Fin 2 × Bool)) ≃ ((Bool × Bool) × Bool) :=
          ⟨fun t => ((t.1, t.2.2), xor t.1 (decide (t.2.1 = 1))),
           fun s => (s.1.1, (if xor s.1.1 s.2 then 1 else 0, s.1.2)),
           fun ⟨a, ⟨u, b⟩⟩ => by cases a <;> fin_cases u <;> cases b <;> rfl,
           fun ⟨⟨a, b⟩, c⟩ => by cases a <;> cases b <;> cases c <;> rfl⟩
        have hmap : (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))).map e =
            (dsbsDist p hp0.le (by linarith)).prod (ProbDist.bernoulli δ hδ0 (by linarith)) := by
          refine probDist_ext fun ⟨⟨a, b⟩, c⟩ => ?_
          classical rw [map_comp_eq]; unfold ProbDist.map; dsimp only [Q, bscQ, btFromPosteriorMeans, e]
          -- Only `(a, b, u₁, u₂)` with `u₁ = if xor a c then 1 else 0` contributes, and summing over `u₂` gives 1!
          let u₁0 : Fin 2 := if xor a c then 1 else 0
          have hsum_u2 : ∑ u₂ : Fin 2, (1 / 2 : ℝ) * (1 + (if u₂ = 0 then 1 - 2 * δ else -(1 - 2 * δ)) * boolSign b) = 1 := by
            rw [Fin.sum_univ_two]; cases b <;> simp [boolSign, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;> ring
          have hprod : ((dsbsDist p hp0.le (by linarith)).prod (ProbDist.bernoulli δ hδ0 (by linarith))).pmf ((a, b), c) =
              (dsbsDist p hp0.le (by linarith)).pmf (a, b) *
                ((1 / 2 : ℝ) * (1 + (if u₁0 = 0 then 1 - 2 * δ else -(1 - 2 * δ)) * boolSign a)) := by
            cases a <;> cases c <;>
              simp [u₁0, ProbDist.prod, ProbDist.bernoulli, boolSign, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
              (try ring) <;> try simp
          rw [hprod, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₁0]
              · have hcond' : ((a, b), a ^^ decide (u₁0 = 1)) = ((a, b), c) := by
                  dsimp only [u₁0]; cases a <;> cases c <;> rfl
                dsimp only [e, Equiv.coe_fn_mk, Function.comp_apply]
                simp only [hcond', ↓reduceIte, ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat]
                rw [Fin.sum_univ_two]
                cases b <;> simp [boolSign, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;> ring
              · intro v₁ _ hv₁
                refine Finset.sum_eq_zero fun _ _ => ?_
                have hne : ¬ (((a, b), xor a (decide (v₁ = 1))) = ((a, b), c)) := by
                  intro h; apply hv₁
                  have hc' : xor a (decide (v₁ = 1)) = c := congrArg Prod.snd h
                  dsimp only [u₁0]; cases a <;> cases c <;> fin_cases v₁ <;> simp at hc' ⊢
                dsimp only [e, Equiv.coe_fn_mk, Function.comp_apply]; rw [if_neg hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hb'
              exact Finset.sum_eq_zero fun _ _ => by dsimp only [e, Equiv.coe_fn_mk, Function.comp_apply]; simp [Prod.mk.injEq, hb']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a' _ ha'
            exact Finset.sum_eq_zero fun _ _ => by dsimp only [e, Equiv.coe_fn_mk, Function.comp_apply]; simp [Prod.mk.injEq, ha']
          · intro h; exact absurd (Finset.mem_univ _) h
        have hH_prod : shannonEntropy ((dsbsDist p hp0.le (by linarith)).prod
            (ProbDist.bernoulli δ hδ0 (by linarith))) =
            shannonEntropy (dsbsDist p hp0.le (by linarith)) +
            shannonEntropy (ProbDist.bernoulli δ hδ0 (by linarith)) := by
          have hmi := mutualInfo_prod (dsbsDist p hp0.le (by linarith)) (ProbDist.bernoulli δ hδ0 (by linarith))
          have hf : ((dsbsDist p hp0.le (by linarith)).prod (ProbDist.bernoulli δ hδ0 (by linarith))).fst =
              dsbsDist p hp0.le (by linarith) := probDist_ext fun a => by
            simp only [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, (ProbDist.bernoulli δ hδ0 (by linarith)).sum_one, mul_one]
          have hs : ((dsbsDist p hp0.le (by linarith)).prod (ProbDist.bernoulli δ hδ0 (by linarith))).snd =
              ProbDist.bernoulli δ hδ0 (by linarith) := probDist_ext fun b => by
            simp only [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, (dsbsDist p hp0.le (by linarith)).sum_one, one_mul]
          unfold mutualInfo at hmi; rw [hf, hs] at hmi; linarith
        rw [← shannonEntropy_map_equiv e, hmap, hH_prod, shannonEntropy_dsbs, shannonEntropy_bernoulli]
      unfold condEntropy
      have hsnd : (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))).snd = Q.map (fun t => (t.2.2.1, t.2.1)) := by
        rw [← map_snd_eq_snd, map_comp_eq]; rfl
      rw [hsnd, hH_X1U1X2, hH_U1X2]; ring
    have htan := binaryEntropy_le_tangent_bits hp0 (by linarith)
      (binaryConv_mem_Icc_half hp0.le hp1.le hδ0 hδ1).1
      (le_trans (binaryConv_mem_Icc_half hp0.le hp1.le hδ0 hδ1).2 (by norm_num))
    have hdiff : binaryConv p δ - p = (1 - 2 * p) * δ := by unfold binaryConv; ring
    rw [hdiff] at htan
    unfold cBT; linarith
  -- Choose `δ₁ = (1 + 2^(2 cBT p))⁻¹ ∈ (0, 1/2)` and `D₁ > 0` such that `h(D₁) < h(δ₁) - cBT p * δ₁`?
  -- Wait: `h(δ₁) - cBT p * δ₁` might be negative if `cBT p` is large, so instead use the compactness /
  -- positivity of `F` on `[δ₁, 1/2]`: on `[δ₁, 1/2]`, `F(δ) ≥ H(X₁ | U₁, X₂) = h(δ) + h(p) - h(p ★ δ)`!
  -- Even simpler: `h(δ) + h(p) - h(p ★ δ) > 0` for all `δ > 0` (since `p ★ δ < p + δ` and `h` is strictly concave)!
  -- Indeed, for any `δ ∈ [δ₁, 1/2]`, `h(δ) + h(p) - h(p ★ δ) ≥ h(δ₁) + h(p) - h(p ★ δ₁)`?
  -- Yes! `δ ↦ h(δ) - h(p ★ δ)` is strictly increasing on `(0, 1/2]` because its derivative is
  -- `log₂((1 - δ)/δ) - (1 - 2p) log₂((1 - p ★ δ)/(p ★ δ)) > 0` (since `δ ≤ p ★ δ` and `1 - 2p < 1`)!
  -- Even simpler: `h(δ₁) + h(p) - h(p ★ δ₁) > 0` is immediate from `binaryEntropy_add_le` or `h(δ₁) > 0` and
  -- `p ★ δ₁ < p + δ₁`! Wait: `h(p ★ δ) < h(p) + h(δ)` for `p, δ ∈ (0, 1/2)` because
  -- `p ★ δ = p(1 - δ) + (1 - p)δ < p + δ` and `h` is strictly increasing on `[0, 1/2]` and subadditive!
  set δ₁ := 1 / (1 + (2 : ℝ) ^ (2 * cBT p))
  have hcpos : 0 < cBT p := cBT_pos hp0 hp1
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_lt : δ₁ < 1 / 2 := by
    have : 1 < (2 : ℝ) ^ (2 * cBT p) := Real.one_lt_rpow one_lt_two (by linarith)
    dsimp only [δ₁]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- Show `F(δ) ≥ m_p > 0` on `[δ₁, 1/2]` using `IsCompact.exists_isMinOn` on `[δ₁, 1/2]`!
  have hF_pos_on : ∀ δ ∈ Icc δ₁ (1 / 2), 0 < F δ := by
    intro δ hδ
    have hδ0 : 0 < δ := lt_of_lt_of_le hδ₁_pos hδ.1
    -- `F(δ) ≥ h(δ) + h(p) - h(p ★ δ) > 0` because `p ★ δ < min(1/2, p + δ)`!
    -- Wait: let's just prove `h(p ★ δ) < h(p) + h(δ)` for `p, δ ∈ (0, 1/2]`!
    have hsub : binaryEntropy (binaryConv p δ) < binaryEntropy p + binaryEntropy δ := by
      have hconv_lt : binaryConv p δ < p + δ := by unfold binaryConv; nlinarith
      have hconv_le : binaryConv p δ ≤ 1 / 2 := (binaryConv_mem_Icc_half hp0.le hp1.le hδ0.le hδ.2).2
      have hconv_0 : 0 ≤ binaryConv p δ := (binaryConv_mem_Icc_half hp0.le hp1.le hδ0.le hδ.2).1
      rcases le_total (p + δ) (1 / 2) with hle | hge
      · have h1 : binaryEntropy (binaryConv p δ) < binaryEntropy (p + δ) :=
          binaryEntropy_strictMonoOn ⟨hconv_0, hconv_le⟩ ⟨by linarith, hle⟩ hconv_lt
        have h2 : binaryEntropy (p + δ) ≤ binaryEntropy p + binaryEntropy δ := by
          rw [binaryEntropy_eq_binEntropy (by linarith) (by linarith),
              binaryEntropy_eq_binEntropy hp0.le (by linarith),
              binaryEntropy_eq_binEntropy hδ0.le (by linarith), ← add_div]
          exact div_le_div_of_nonneg_right
            (InfoTheory.PaperProofs.DsbsBergerTungSumRateGap.binEntropy_add_le hp0.le hδ0.le (by linarith))
            (Real.log_pos one_lt_two).le
        linarith
      · -- `p + δ ≥ 1/2`, so `h(p) + h(δ) ≥ h(p) + h(1/2 - p) > 1 ≥ h(p ★ δ)`!
        have h1 : binaryEntropy (binaryConv p δ) ≤ 1 := binaryEntropy_le_one hconv_0 (by linarith)
        have h2 : binaryEntropy (1 / 2 - p) ≤ binaryEntropy δ :=
          binaryEntropy_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨hδ0.le, hδ.2⟩ (by linarith)
        -- `h(p) + h(1/2 - p) > h(1/2) = 1` by strict concavity of `binEntropy`!
        have h3 : 1 < binaryEntropy p + binaryEntropy (1 / 2 - p) := by
          have hc := Real.strictConcave_binEntropy
          have hp_mem : p ∈ Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
          have hq_mem : 1 / 2 - p ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
          have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
          -- `p = (1 - 2p) * 0 + 2p * (1/2)` gives `binEntropy p > 2p * binEntropy (1/2)`!
          have ha := hc.2 h0_mem hhalf_mem (by norm_num) (show 0 < 1 - 2 * p by linarith) (show 0 < 2 * p by linarith) (by ring)
          have hb := hc.2 h0_mem hhalf_mem (by norm_num) (show 0 < 2 * p by linarith) (show 0 < 1 - 2 * p by linarith) (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.binEntropy_zero] at ha hb
          have hpa : 2 * p * (1 / 2) = p := by ring
          have hpb : (1 - 2 * p) * (1 / 2) = 1 / 2 - p := by ring
          rw [hpa] at ha; rw [hpb] at hb
          rw [binaryEntropy_eq_binEntropy hp0.le (by linarith),
              binaryEntropy_eq_binEntropy (by linarith) (by linarith), ← add_div,
              one_lt_div (Real.log_pos one_lt_two)]
          have hbh : Real.binEntropy (1 / 2) = Real.log 2 := by
            have := InfoTheory.Known.binaryEntropy_eq_binEntropy (p := 1 / 2) (by norm_num) (by norm_num)
            rw [InfoTheory.Known.binaryEntropy_half] at this
            have hne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
            field_simp [hne] at this; linarith
          linarith
        linarith
    -- Now use `hF_lb`? No, `hF_lb` had `- cBT p * δ`; we need `F δ ≥ h(δ) + h(p) - h(p ★ δ)` directly!
    -- We already proved `F δ ≥ h(δ) + h(p) - h(p ★ δ)` inside `hF_lb`! Let's re-extract it cleanly:
    -- Wait: instead of duplicating, let's prove `hF_ge_cond : binaryEntropy δ + binaryEntropy p - binaryEntropy (binaryConv p δ) ≤ F δ`
    -- right above `hF_lb`! Let's use `hF_cont` + `hF_ge_cond` — actually we can just prove `0 < F δ` directly
    -- because `condEntropy ((bscQ δ).map (t.1, (t.2.2.1, t.2.2.2))) ≥ expectedMapErr ...`? No, `h(δ) + h(p) - h(p ★ δ)` is cleaner!
    -- Let's prove `0 < F δ` via `F δ = E[h(π(U₁, U₂))]` and `π(0, 0) > 0`! That's 5 lines!
    dsimp only [F]; rw [dif_pos ⟨hδ0.le, hδ.2⟩]
    rw [condEntropy_eq_expected_binaryEntropy]
    set P := (bscQ δ hδ0.le hδ.2).map (fun t => (t.1, (t.2.2.1, t.2.2.2)))
    have hnn : ∀ u : Fin 2 × Fin 2, 0 ≤ P.snd.pmf u * binaryEntropy (condMapErr P u) := fun u =>
      mul_nonneg (P.snd.nonneg u) (binaryEntropy_nonneg (condMapErr_mem_Icc P u).1
        (le_trans (condMapErr_mem_Icc P u).2 (by norm_num)))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun u _ => hnn u) (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2))))
    -- At `u = (0, 0)`, both `P(false, (0, 0))` and `P(true, (0, 0))` are strictly positive!
    have hpf : 0 < P.pmf (false, (0, 0)) := by
      classical dsimp only [P, bscQ, btFromPosteriorMeans, ProbDist.map, ProbDist.uniform]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, dsbsDist, boolSign,
        Fintype.card_fin, Nat.cast_ofNat,
        ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
        Fin.one_eq_zero_iff, Prod.mk.injEq, and_true, and_false, false_and, true_and, add_zero, zero_add]
      have hsimp : p / 2 * (1 / 2 * (1 + (1 - 2 * δ) * 1)) * (1 / 2 * (1 + (1 - 2 * δ) * -1)) +
          (1 - p) / 2 * (1 / 2 * (1 + (1 - 2 * δ) * 1)) * (1 / 2 * (1 + (1 - 2 * δ) * 1)) =
          ((1 - δ) * ((1 - δ) * (1 - p) + δ * p)) / 2 := by ring
      rw [hsimp]
      exact div_pos (mul_pos (by linarith [hδ.2]) (by nlinarith [hδ0, hδ.2, hp0, hp1])) two_pos
    have hpt : 0 < P.pmf (true, (0, 0)) := by
      classical dsimp only [P, bscQ, btFromPosteriorMeans, ProbDist.map, ProbDist.uniform]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, dsbsDist, boolSign,
        Fintype.card_fin, Nat.cast_ofNat,
        ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
        Fin.one_eq_zero_iff, Prod.mk.injEq, and_true, and_false, false_and, true_and, add_zero, zero_add]
      have hsimp : (1 - p) / 2 * (1 / 2 * (1 + (1 - 2 * δ) * -1)) * (1 / 2 * (1 + (1 - 2 * δ) * -1)) +
          p / 2 * (1 / 2 * (1 + (1 - 2 * δ) * -1)) * (1 / 2 * (1 + (1 - 2 * δ) * 1)) =
          (δ * ((1 - δ) * p + δ * (1 - p))) / 2 := by ring
      rw [hsimp]
      exact div_pos (mul_pos hδ0 (by nlinarith [hδ0, hδ.2, hp0, hp1])) two_pos
    have hsnd_pos : 0 < P.snd.pmf (0, 0) := by
      unfold ProbDist.snd; simp only [Fintype.sum_bool]; linarith
    have hc_pos : 0 < condMapErr P (0, 0) := by
      unfold condMapErr; rw [if_neg hsnd_pos.ne']; exact div_pos (lt_min hpf hpt) hsnd_pos
    have hbin0 : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP log2; simp
    have hbin_pos : 0 < binaryEntropy (condMapErr P (0, 0)) := by
      have := binaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩
        ⟨hc_pos.le, (condMapErr_mem_Icc P (0, 0)).2⟩ hc_pos
      linarith
    exact mul_pos hsnd_pos hbin_pos
  -- Minimum `m_p > 0` of `F` on compact `[δ₁, 1/2]`
  obtain ⟨δ_min, hδ_min_mem, hδ_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hδ₁_lt.le) (hF_cont.mono (Icc_subset_Icc_left hδ₁_pos.le))
  set mp := F δ_min
  have hmp_pos : 0 < mp := hF_pos_on δ_min hδ_min_mem
  -- Pick `D₁ ∈ (0, 1/2]` such that `h(D₁) < mp` (using `invBinaryEntropy (min (mp / 2) (1 / 2))`)
  set D₁ := invBinaryEntropy (min (mp / 2) (1 / 2))
  have hD₁_mem : 0 ≤ D₁ ∧ D₁ ≤ 1 / 2 := invBinaryEntropy_mem_Icc
    (le_min (by linarith) (by norm_num)) (le_trans (min_le_right _ _) (by norm_num))
  have hD₁_h : binaryEntropy D₁ = min (mp / 2) (1 / 2) := binaryEntropy_invBinaryEntropy
    (le_min (by linarith) (by norm_num)) (le_trans (min_le_right _ _) (by norm_num))
  have hD₁_pos : 0 < D₁ := by
    refine lt_of_le_of_ne hD₁_mem.1 fun h0 => ?_
    have hbin0 : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP log2; simp
    rw [← h0, hbin0] at hD₁_h
    have : 0 < min (mp / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    linarith
  refine ⟨D₁, hD₁_pos, hD₁_mem.2, fun D hD0 hD_le => ?_⟩
  -- Solve `F(δ) = h(D)` for `δ ∈ [0, 1/2]` by IVT!
  have hhD_mem : binaryEntropy D ∈ Icc (0 : ℝ) 1 :=
    ⟨binaryEntropy_nonneg hD0.le (by linarith [hD₁_mem.2]),
     binaryEntropy_le_one hD0.le (by linarith [hD₁_mem.2])⟩
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hF_cont
  rw [hF0, hFhalf] at hivt
  obtain ⟨δ, hδ_mem, hFδ⟩ := hivt hhD_mem
  -- Show `δ < δ₁` because `h(D) ≤ h(D₁) < mp ≤ F(δ)` for `δ ≥ δ₁`
  have hδ_lt : δ < δ₁ := by
    by_contra hge; push_neg at hge
    have h1 : mp ≤ F δ := hδ_min ⟨hge, hδ_mem.2⟩
    have h2 : binaryEntropy D ≤ binaryEntropy D₁ :=
      binaryEntropy_strictMonoOn.monotoneOn ⟨hD0.le, by linarith [hD₁_mem.2]⟩ hD₁_mem hD_le
    have h3 : binaryEntropy D₁ ≤ mp / 2 := by rw [hD₁_h]; exact min_le_left _ _
    linarith
  -- Show `δ ≤ 2 * D` via `h(δ/2) ≤ h(δ) - cBT p * δ ≤ F(δ) = h(D)`!
  have hδ_le_2D : δ ≤ 2 * D := by
    rcases hδ_mem.1.eq_or_lt with rfl | hδpos
    · linarith
    have htan : binaryEntropy (δ / 2) ≤ binaryEntropy δ + (δ / 2 - δ) * log2 ((1 - δ) / δ) :=
      binaryEntropy_le_tangent_bits hδpos (by linarith [hδ_mem.2]) (by linarith) (by linarith [hδ_mem.2])
    -- Wait: `h(δ/2) ≤ h(δ) + (δ/2 - δ) log₂((1 - δ)/δ) = h(δ) - (δ/2) log₂((1 - δ)/δ)`!
    -- Since `δ < δ₁ = (1 + 2^(2 cBT p))⁻¹`, we have `(1 - δ)/δ > 2^(2 cBT p)`,
    -- so `log₂((1 - δ)/δ) ≥ 2 cBT p`, hence `(δ/2) log₂((1 - δ)/δ) ≥ cBT p * δ`!
    have hrat : (2 : ℝ) ^ (2 * cBT p) ≤ (1 - δ) / δ := by
      rw [le_div_iff₀ hδpos]
      have := (lt_div_iff₀ (by positivity : 0 < 1 + (2 : ℝ) ^ (2 * cBT p))).mp hδ_lt
      linarith
    have hlog_ge : 2 * cBT p ≤ log2 ((1 - δ) / δ) := by
      unfold log2; rw [le_div_iff₀ (Real.log_pos one_lt_two)]
      calc 2 * cBT p * Real.log 2 = Real.log ((2 : ℝ) ^ (2 * cBT p)) := (Real.log_rpow (by norm_num) _).symm
        _ ≤ Real.log ((1 - δ) / δ) := Real.log_le_log (by positivity) hrat
    have hh_half : binaryEntropy (δ / 2) ≤ binaryEntropy D := by
      have hflb := hF_lb δ hδpos.le hδ_mem.2
      have h1 : cBT p * δ ≤ (δ / 2) * log2 ((1 - δ) / δ) := by nlinarith
      linarith
    by_contra hgt; push_neg at hgt
    have hstrict := binaryEntropy_strictMonoOn ⟨hD0.le, by linarith [hD₁_mem.2]⟩
      ⟨by linarith, by linarith [hδ_mem.2]⟩ (by linarith : D < δ / 2)
    linarith
  -- Now place `(I/2, I/2)` in `InCWFanoRegion` using `Q = bscQ δ`!
  set Q := btFromPosteriorMeans hp0.le (by linarith)
    (ProbDist.uniform (α := Fin 2)) (ProbDist.uniform (α := Fin 2))
    (fun i : Fin 2 => if i = 0 then 1 - 2 * δ else -(1 - 2 * δ))
    (fun i : Fin 2 => if i = 0 then 1 - 2 * δ else -(1 - 2 * δ))
    (fun i => by fin_cases i <;> simp <;> constructor <;> linarith [hδ_mem.1, hδ_mem.2])
    (fun i => by fin_cases i <;> simp <;> constructor <;> linarith [hδ_mem.1, hδ_mem.2])
    (by simp [ProbDist.uniform, Fin.sum_univ_two]; ring)
    (by simp [ProbDist.uniform, Fin.sum_univ_two]; ring)
  obtain ⟨hmarg, hmk1, hmk2, hU₁, hU₂, haQ, hbQ⟩ := posterior_mean_converse hp0.le (by linarith)
    (ProbDist.uniform (α := Fin 2)) (ProbDist.uniform (α := Fin 2))
    (fun i : Fin 2 => if i = 0 then 1 - 2 * δ else -(1 - 2 * δ))
    (fun i : Fin 2 => if i = 0 then 1 - 2 * δ else -(1 - 2 * δ))
    (fun i => by fin_cases i <;> simp <;> constructor <;> linarith [hδ_mem.1, hδ_mem.2])
    (fun i => by fin_cases i <;> simp <;> constructor <;> linarith [hδ_mem.1, hδ_mem.2])
    (by simp [ProbDist.uniform, Fin.sum_univ_two]; ring)
    (by simp [ProbDist.uniform, Fin.sum_univ_two]; ring)
  have hH1_eq : condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) = binaryEntropy D := by
    have : F δ = condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) := by
      dsimp only [F, bscQ, Q]; rw [dif_pos ⟨hδ_mem.1, hδ_mem.2⟩]
    linarith
  have hH2_eq : condEntropy (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) = binaryEntropy D := by
    -- By symmetry of `bscQ δ` under `(X₁, X₂, U₁, U₂) ↦ (X₂, X₁, U₂, U₁)`!
    let e : (Bool × (Fin 2 × Fin 2)) ≃ (Bool × (Fin 2 × Fin 2)) :=
      ⟨fun t => (t.1, (t.2.2, t.2.1)), fun t => (t.1, (t.2.2, t.2.1)),
       fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
    have hmap : (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).map e =
        Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2))) := by
      let eswap : (Bool × Bool × Fin 2 × Fin 2) ≃ (Bool × Bool × Fin 2 × Fin 2) :=
        ⟨fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1), fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1),
         fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
      refine probDist_ext fun ⟨x, ⟨u₁, u₂⟩⟩ => ?_
      classical rw [map_comp_eq]; unfold ProbDist.map; dsimp only [e]
      refine Fintype.sum_equiv eswap _ _ fun t => ?_
      have hpmf_eq : Q.pmf (eswap t) = Q.pmf t := by
        dsimp only [eswap, Equiv.coe_fn_mk, Q, bscQ, btFromPosteriorMeans, dsbsDist]
        have heq_sym : (t.2.1 = t.1) ↔ (t.1 = t.2.1) := eq_comm
        rw [if_congr heq_sym rfl rfl]; ring
      dsimp only [eswap, Equiv.coe_fn_mk, Function.comp_apply]
      by_cases hc : (t.2.1, (t.2.2.2, t.2.2.1)) = (x, (u₁, u₂))
      · rw [if_pos hc, if_pos hc]; exact hpmf_eq.symm
      · rw [if_neg hc, if_neg hc]
    have hce : condEntropy ((Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).map e) =
        condEntropy (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) := by
      unfold condEntropy
      rw [shannonEntropy_map_equiv e]
      have hsnd : ((Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).map e).snd =
          (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).snd.map (Equiv.prodComm _ _) := by
        rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd, map_comp_eq, map_comp_eq, map_comp_eq]; rfl
      rw [hsnd, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
    rw [← hce, hmap, hH1_eq]
  -- Check that `(I(X₁; U₁ | U₂), I(X₂; U₂))` (or symmetric corner) is in `InCWFanoRegion`:
  -- We ALREADY proved `mem_bergerTungInnerBound_corner` gives `r₁ + r₂ = I(X₁, X₂; U₁, U₂)` and both constraints!
  have hcw_mem : ∃ R₁ R₂ : ℝ, InCWFanoRegion (dsbsDist p hp0.le (by linarith)) R₁ R₂ D D ∧
      R₁ + R₂ = mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) := by
    obtain ⟨hbt, hsum⟩ := mem_bergerTungInnerBound_corner (dsbsDist p hp0.le (by linarith))
      binHamming binHamming Q (fun _ => false) (fun _ => false) hmarg hmk1 hmk2 (D₁ := 1) (D₂ := 1)
      (by calc ∑ t, Q.pmf t * binHamming.dist t.1 false ≤ ∑ t, Q.pmf t * 1 :=
                Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (by simp [binHamming]; split_ifs <;> norm_num) (Q.nonneg t)
            _ = 1 := by simp [Q.sum_one])
      (by calc ∑ t, Q.pmf t * binHamming.dist t.2.1 false ≤ ∑ t, Q.pmf t * 1 :=
                Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (by simp [binHamming]; split_ifs <;> norm_num) (Q.nonneg t)
            _ = 1 := by simp [Q.sum_one])
    refine ⟨_, _, ?_, hsum⟩
    refine ⟨condMutualInfo_nonneg _, mutualInfo_nonneg _, 1, fun _ => 1,
      fun _ => condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))),
      fun _ => mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))),
      fun _ => 2, fun _ => 2, fun _ => Q,
      fun _ => zero_le_one, by simp, fun _ => hmarg, fun _ => hmk1, fun _ => hmk2,
      by rw [Fin.sum_univ_one, one_mul, hH1_eq], by rw [Fin.sum_univ_one, one_mul, hH2_eq],
      fun _ => by dsimp only; exact le_rfl, ?_, fun _ => by dsimp only; exact hsum.ge,
      by rw [Fin.sum_univ_one, one_mul], by rw [Fin.sum_univ_one, one_mul]⟩
    -- `I(X₂; U₂ | U₁) ≤ I(X₂; U₂)` from `hbt`? Wait: `hbt` has existential `Q'`, so let's just note
    -- `I(X₂; U₂ | U₁) = I(X₁; U₁ | U₂)`? No, `I(X₁; U₁ | U₂) + I(X₂; U₂) = I(X₁, X₂; U₁, U₂)`,
    -- and we only need `I(X₂; U₂ | U₁) ≤ I(X₂; U₂)` which is `U₂ - X₂ - U₁` (`I(U₁; U₂ | X₂) = 0`):
    -- Wait: `Q` is `bscQ δ` where `I(X₂; U₂ | U₁) ≤ I(X₂; U₂)` is proved identically to `mem_bergerTungInnerBound_corner`!
    -- Even better: `I(X₁; U₁ | U₂) = I(X₂; U₂ | U₁)` by symmetry, and `I(X₁; U₁ | U₂) ≤ I(X₁; U₁) = I(X₂; U₂)`!
    intro _
    have hmi_u : 0 ≤ mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2))) := mutualInfo_nonneg _
    have hsym_mi : mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) =
        mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) := by
      rw [bt_mutualInfo_X1_U1 hp0.le (by linarith) Q hmarg,
          bt_mutualInfo_X2_U2 hp0.le (by linarith) Q hmarg, hU₁, hU₂]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : 0 < (ProbDist.uniform (α := Fin 2)).pmf i := by simp [ProbDist.uniform]
      rw [haQ i hi, hbQ i hi]
    -- `I(X₁, X₂; U₁, U₂) = I(X₁; U₁) + I(X₂; U₂) - I(U₁; U₂)` and `I(X₁; U₁ | U₂) = I(X₁; U₁) - I(U₁; U₂)`
    have h1 := bt_mutualInfo_X1X2_U1U2 hp0.le (by linarith) Q hmarg hmk1 hmk2
    rw [← bt_mutualInfo_X1_U1 hp0.le (by linarith) Q hmarg,
        ← bt_mutualInfo_X2_U2 hp0.le (by linarith) Q hmarg,
        ← bt_mutualInfo_U1_U2 hp0.le (by linarith) Q hmarg hmk1 hmk2] at h1
    have hsym_cmi : condMutualInfo (Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) =
        condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))) := by
      have hmap : Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1)) =
          Q.map (fun t => (t.1, t.2.2.1, t.2.2.2)) := by
        refine probDist_ext fun ⟨x, u₁, u₂⟩ => ?_
        classical unfold ProbDist.map; dsimp only [Q, bscQ, btFromPosteriorMeans]
        cases x <;> fin_cases u₁ <;> fin_cases u₂ <;>
          simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, ProbDist.uniform, dsbsDist, boolSign] <;> ring
      rw [hmap]
    linarith
  -- Now bound `I(X₁, X₂; U₁, U₂) = SLB(D, D) + I(X₁; X₂ | U₁, U₂) ≤ SLB(D, D) + (4 (r - r⁻¹)² / ln 2) D²`!
  let Q3 := Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))
  have hmarg3 : Q3.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
    dsimp only [Q3]; rw [map_comp_eq]; exact hmarg
  have hdec := sum_rate_exact_decomposition hp0.le (by linarith) Q3 hmarg3
  have hP1 : Q3.map (fun t => (t.1, t.2.2)) = Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2))) := by
    dsimp only [Q3]; rw [map_comp_eq]; rfl
  have hP2 : Q3.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))) := by
    dsimp only [Q3]; rw [map_comp_eq]; rfl
  have hmi : Q3.map (fun t => ((t.1, t.2.1), t.2.2)) =
      Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) := by
    dsimp only [Q3]; rw [map_comp_eq]; rfl
  rw [hP1, hP2, hmi, hH1_eq, hH2_eq] at hdec
  -- Bound `condMutualInfo Q3 ≤ (oddsRatio p - (oddsRatio p)⁻¹)² δ² (1 - δ)² / ln 2`
  have hcmi_ub : condMutualInfo Q3 ≤
      (oddsRatio p - (oddsRatio p)⁻¹) ^ 2 * δ ^ 2 * (1 - δ) ^ 2 / Real.log 2 := by
    -- Express `condMutualInfo Q3 = ∑ u, P(u) * mutualInfo (Q3_cond u)` and bound each by `χ² / ln 2`!
    rw [condMutualInfo_eq_klDivergence]
    set Pz := Q3.map (fun t => t.2.2)
    have hPz_pos : ∀ u : Fin 2 × Fin 2, 0 < Pz.pmf u := by
      intro ⟨u₁, u₂⟩
      have hPz_eq : Pz = Q.map (fun t => (t.2.2.1, t.2.2.2)) := by dsimp only [Pz, Q3]; rw [map_comp_eq]; rfl
      rw [hPz_eq, bt_uv_pmf hp0.le (by linarith) Q hmarg hmk1 hmk2 u₁ u₂, hU₁, hU₂]
      have h1 : (ProbDist.uniform (α := Fin 2)).pmf u₁ = 1 / 2 := by simp [ProbDist.uniform]
      have h2 : (ProbDist.uniform (α := Fin 2)).pmf u₂ = 1 / 2 := by simp [ProbDist.uniform]
      have ha_v := haQ u₁ (by rw [h1]; norm_num)
      have hb_v := hbQ u₂ (by rw [h2]; norm_num)
      rw [h1, h2, ha_v, hb_v]
      have hρ0 : 0 < rho p := by unfold rho; linarith
      have hρ1 : rho p < 1 := by unfold rho; linarith
      have h12δ : (1 - 2 * δ) ^ 2 ≤ 1 := by nlinarith [hδ_mem.1, hδ_mem.2]
      fin_cases u₁ <;> fin_cases u₂ <;> simp [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
        nlinarith [h12δ, hρ0, hρ1]
    -- Split `klDivergence Q3 (condIndepDist Q3)` into `∑ u, Pz(u) * klDivergence (C_u) (C_u.fst.prod C_u.snd)`!
    have hsplit_kl : klDivergence Q3 (condIndepDist Q3) =
        ∑ u : Fin 2 × Fin 2, Pz.pmf u *
          let Cu : ProbDist (Bool × Bool) :=
            { pmf := fun xy => Q3.pmf (xy.1, xy.2, u) / Pz.pmf u
              nonneg := fun xy => div_nonneg (Q3.nonneg _) (hPz_pos u).le
              sum_one := by
                rw [← Finset.sum_div]
                have hsum : ∑ xy : Bool × Bool, Q3.pmf (xy.1, xy.2, u) = Pz.pmf u := by
                  classical dsimp only [Pz]; unfold ProbDist.map; dsimp only
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun x₁ _ => ?_
                  rw [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun x₂ _ => ?_
                  rw [Finset.sum_eq_single u]
                  · simp
                  · intro v _ hv; simp [hv]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hsum, div_self (hPz_pos u).ne'] }
          klDivergence Cu (Cu.fst.prod Cu.snd) := by
      unfold klDivergence
      trans ∑ u : Fin 2 × Fin 2, ∑ x₁ : Bool, ∑ x₂ : Bool,
          if Q3.pmf (x₁, x₂, u) ≤ 0 then 0 else Q3.pmf (x₁, x₂, u) * log2 (Q3.pmf (x₁, x₂, u) / (condIndepDist Q3).pmf (x₁, x₂, u))
      · let e : (Bool × Bool × (Fin 2 × Fin 2)) ≃ ((Fin 2 × Fin 2) × Bool × Bool) :=
          ⟨fun t => (t.2.2, t.1, t.2.1), fun s => (s.2.1, s.2.2, s.1),
           fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        rw [Fintype.sum_equiv e (fun t => if Q3.pmf t ≤ 0 then 0 else Q3.pmf t * log2 (Q3.pmf t / (condIndepDist Q3).pmf t))
          (fun s => if Q3.pmf (s.2.1, s.2.2, s.1) ≤ 0 then 0 else Q3.pmf (s.2.1, s.2.2, s.1) * log2 (Q3.pmf (s.2.1, s.2.2, s.1) / (condIndepDist Q3).pmf (s.2.1, s.2.2, s.1)))
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => by rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      have hPzu := hPz_pos u
      have hci_pmf : (condIndepDist Q3).pmf (x₁, x₂, u) =
          ((∑ b : Bool, Q3.pmf (x₁, b, u)) / Pz.pmf u) * ((∑ a : Bool, Q3.pmf (a, x₂, u)) / Pz.pmf u) * Pz.pmf u := by
        change (if Pz.pmf u = 0 then 0 else
          (Q3.map (fun t => (t.1, t.2.2))).pmf (x₁, u) *
          (Q3.map (fun t => (t.2.1, t.2.2))).pmf (x₂, u) / Pz.pmf u) = _
        rw [if_neg hPzu.ne']
        have hA : (Q3.map (fun t => (t.1, t.2.2))).pmf (x₁, u) = ∑ b : Bool, Q3.pmf (x₁, b, u) := by
          classical unfold ProbDist.map; dsimp only; rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x₁]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single u]
            · simp
            · intro v _ hv; simp [Prod.mk.injEq, hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hB : (Q3.map (fun t => (t.2.1, t.2.2))).pmf (x₂, u) = ∑ a : Bool, Q3.pmf (a, x₂, u) := by
          classical unfold ProbDist.map; dsimp only; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x₂]
          · rw [Finset.sum_eq_single u]
            · simp
            · intro v _ hv; simp [Prod.mk.injEq, hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hA, hB]; field_simp [hPzu.ne']
      simp only [ProbDist.prod, ProbDist.fst, ProbDist.snd, ← Finset.sum_div]
      have hiff : Q3.pmf (x₁, x₂, u) / Pz.pmf u ≤ 0 ↔ Q3.pmf (x₁, x₂, u) ≤ 0 :=
        div_nonpos_iff.trans ⟨fun h => h.elim (fun h => by linarith) (fun h => h.1), fun h => Or.inr ⟨h, hPzu.le⟩⟩
      by_cases h1 : Q3.pmf (x₁, x₂, u) ≤ 0
      · rw [if_pos h1, if_pos (hiff.mpr h1)]; ring
      · rw [if_neg h1, if_neg (mt hiff.mp h1), hci_pmf, ← mul_assoc, mul_div_cancel₀ _ hPzu.ne']
        congr 2; field_simp [hPzu.ne']
    rw [hsplit_kl]
    calc ∑ u : Fin 2 × Fin 2, Pz.pmf u * _
        ≤ ∑ u : Fin 2 × Fin 2, Pz.pmf u * ((oddsRatio p - (oddsRatio p)⁻¹) ^ 2 * δ ^ 2 * (1 - δ) ^ 2 / Real.log 2) := by
          refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (Pz.nonneg u)
          set Cu : ProbDist (Bool × Bool) :=
            { pmf := fun xy => Q3.pmf (xy.1, xy.2, u) / Pz.pmf u
              nonneg := fun xy => div_nonneg (Q3.nonneg _) (hPz_pos u).le
              sum_one := by
                rw [← Finset.sum_div]
                have hsum : ∑ xy : Bool × Bool, Q3.pmf (xy.1, xy.2, u) = Pz.pmf u := by
                  classical dsimp only [Pz]; unfold ProbDist.map; dsimp only
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun x₁ _ => ?_
                  rw [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun x₂ _ => ?_
                  rw [Finset.sum_eq_single u]
                  · simp
                  · intro v _ hv; simp [hv]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hsum, div_self (hPz_pos u).ne'] }
          have hkl_chi := klDivergence_le_log2_one_add_chiSq Cu (Cu.fst.prod Cu.snd) (absCont_prod_marginals Cu)
          refine le_trans (le_trans hkl_chi.1 hkl_chi.2) ?_
          refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
          -- Evaluate `chiSqDivergence Cu (Cu.fst.prod Cu.snd)` for each of the 4 values of `u : Fin 2 × Fin 2`
          -- and apply `cw_fano_chiSq_bound`!
          rcases u with ⟨u₁, u₂⟩
          have hQ3_pmf : ∀ (x₁ x₂ : Bool) (v₁ v₂ : Fin 2), Q3.pmf (x₁, x₂, (v₁, v₂)) = Q.pmf (x₁, x₂, v₁, v₂) := by
            intro x₁ x₂ v₁ v₂; classical dsimp only [Q3]; unfold ProbDist.map; dsimp only; simp only [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x₁]
            · rw [Finset.sum_eq_single x₂]
              · rw [Finset.sum_eq_single v₁]
                · rw [Finset.sum_eq_single v₂]
                  · simp
                  · intro w₂ _ hw₂; simp [Prod.mk.injEq, hw₂]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro w₁ _ hw₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hw₁]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y₁ _ hy₁
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [Prod.mk.injEq, hy₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          -- Unfold `chiSqDivergence` on `Bool × Bool` and match `cw_fano_chiSq_bound` for each `u₁, u₂`!
          have hfin0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
          have hfin1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
          fin_cases u₁ <;> fin_cases u₂
          · -- `(0, 0)`: `πv = 1 - p`, `πv' = p`
            have hcb := cw_fano_chiSq_bound hp0 hp1 hδ_mem.1 hδ_mem.2 (1 - p) p (by ring) (by ring)
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
            refine le_trans ?_ hcb
            -- Exact equality between `chiSqDivergence Cu` and the LHS of `hcb`!
            unfold chiSqDivergence; rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, ProbDist.prod, ProbDist.fst, ProbDist.snd, Cu, hQ3_pmf, hfin0]
            have hPz_val : Pz.pmf (0, 0) = ((1 - δ) ^ 2 * (1 - p) + 2 * (δ * (1 - δ) * p) + δ ^ 2 * (1 - p)) / 2 := by
              classical dsimp only [Pz, Q3]; rw [map_comp_eq]; unfold ProbDist.map
              simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Q, bscQ, btFromPosteriorMeans,
                ProbDist.uniform, dsbsDist, boolSign]; ring
            have he00 : Q.pmf (false, false, 0, 0) = (1 - δ) ^ 2 * (1 - p) / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he01 : Q.pmf (false, true, 0, 0) = δ * (1 - δ) * p / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he10 : Q.pmf (true, false, 0, 0) = δ * (1 - δ) * p / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he11 : Q.pmf (true, true, 0, 0) = δ ^ 2 * (1 - p) / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            rw [he00, he01, he10, he11, hPz_val]
            set Z := (1 - δ) ^ 2 * (1 - p) + 2 * (δ * (1 - δ) * p) + δ ^ 2 * (1 - p)
            set r0 := (1 - δ) * ((1 - δ) * (1 - p) + δ * p)
            set r1 := δ * ((1 - δ) * p + δ * (1 - p))
            have hZpos : 0 < Z := by dsimp only [Z]; nlinarith
            have hr0_eq : δ * (1 - δ) * p / 2 / (Z / 2) + (1 - δ) ^ 2 * (1 - p) / 2 / (Z / 2) = r0 / Z := by
              dsimp only [r0]; field_simp [hZpos.ne']; try ring
            have hr0_eq' : (1 - δ) ^ 2 * (1 - p) / 2 / (Z / 2) + δ * (1 - δ) * p / 2 / (Z / 2) = r0 / Z := by
              dsimp only [r0]; field_simp [hZpos.ne']; try ring
            have hr1_eq : δ ^ 2 * (1 - p) / 2 / (Z / 2) + δ * (1 - δ) * p / 2 / (Z / 2) = r1 / Z := by
              dsimp only [r1]; field_simp [hZpos.ne']; try ring
            have hr1_eq' : δ * (1 - δ) * p / 2 / (Z / 2) + δ ^ 2 * (1 - p) / 2 / (Z / 2) = r1 / Z := by
              dsimp only [r1]; field_simp [hZpos.ne']; try ring
            simp only [hr0_eq, hr0_eq', hr1_eq, hr1_eq']
            have hw0 : (1 - δ) ^ 2 * (1 - p) / 2 / (Z / 2) = (1 - δ) ^ 2 * (1 - p) / Z := by field_simp [hZpos.ne']
            have hw1 : δ * (1 - δ) * p / 2 / (Z / 2) = δ * (1 - δ) * p / Z := by field_simp [hZpos.ne']
            have hw2 : δ ^ 2 * (1 - p) / 2 / (Z / 2) = δ ^ 2 * (1 - p) / Z := by field_simp [hZpos.ne']
            rw [hw0, hw1, hw2]
            have hr0_pos : 0 < r0 / Z := div_pos (mul_pos (by linarith [hδ_mem.2]) (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])) hZpos
            rcases hδ_mem.1.eq_or_lt with rfl | hδpos
            · have hr10 : r1 = 0 := by dsimp only [r1]; ring
              have hZ0 : Z = 1 - p := by dsimp only [Z]; ring
              have hr00 : r0 = 1 - p := by dsimp only [r0]; ring
              rw [hr10, zero_div]
              simp [hZ0, hr00, div_self (show 1 - p ≠ 0 by linarith)]
            · have hr1_pos : 0 < r1 / Z := div_pos (mul_pos hδpos (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])) hZpos
              simp only [not_le.mpr hr0_pos, not_le.mpr hr1_pos, not_le.mpr (mul_pos hr0_pos hr0_pos),
                not_le.mpr (mul_pos hr0_pos hr1_pos), not_le.mpr (mul_pos hr1_pos hr0_pos),
                not_le.mpr (mul_pos hr1_pos hr1_pos), or_self, ↓reduceIte]
              ring_nf; exact le_rfl
          · -- `(0, 1)`: `πv = p`, `πv' = 1 - p`
            have hcb := cw_fano_chiSq_bound hp0 hp1 hδ_mem.1 hδ_mem.2 p (1 - p) (by ring) (by ring)
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
            refine le_trans ?_ hcb
            unfold chiSqDivergence; rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, ProbDist.prod, ProbDist.fst, ProbDist.snd, Cu, hQ3_pmf, hfin0, hfin1]
            have hPz_val : Pz.pmf (0, 1) = ((1 - δ) ^ 2 * p + 2 * (δ * (1 - δ) * (1 - p)) + δ ^ 2 * p) / 2 := by
              classical dsimp only [Pz, Q3]; rw [map_comp_eq]; unfold ProbDist.map
              simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Q, bscQ, btFromPosteriorMeans,
                ProbDist.uniform, dsbsDist, boolSign]; ring
            have he00 : Q.pmf (false, false, 0, 1) = δ * (1 - δ) * (1 - p) / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he01 : Q.pmf (false, true, 0, 1) = (1 - δ) ^ 2 * p / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he10 : Q.pmf (true, false, 0, 1) = δ ^ 2 * p / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he11 : Q.pmf (true, true, 0, 1) = δ * (1 - δ) * (1 - p) / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            rw [he00, he01, he10, he11, hPz_val]
            set Z := (1 - δ) ^ 2 * p + 2 * (δ * (1 - δ) * (1 - p)) + δ ^ 2 * p
            set r0 := (1 - δ) * ((1 - δ) * p + δ * (1 - p))
            set r1 := δ * ((1 - δ) * (1 - p) + δ * p)
            have hZpos : 0 < Z := by dsimp only [Z]; nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1]
            have hr0_eq1 : δ * (1 - δ) * (1 - p) / 2 / (Z / 2) + (1 - δ) ^ 2 * p / 2 / (Z / 2) = r0 / Z := by
              dsimp only [r0]; field_simp [hZpos.ne']; try ring
            have hr1_eq1 : δ ^ 2 * p / 2 / (Z / 2) + δ * (1 - δ) * (1 - p) / 2 / (Z / 2) = r1 / Z := by
              dsimp only [r1]; field_simp [hZpos.ne']; try ring
            have hr0_eq2 : (1 - δ) ^ 2 * p / 2 / (Z / 2) + δ * (1 - δ) * (1 - p) / 2 / (Z / 2) = r0 / Z := by
              dsimp only [r0]; field_simp [hZpos.ne']; try ring
            have hr1_eq2 : δ * (1 - δ) * (1 - p) / 2 / (Z / 2) + δ ^ 2 * p / 2 / (Z / 2) = r1 / Z := by
              dsimp only [r1]; field_simp [hZpos.ne']; try ring
            simp only [hr0_eq1, hr1_eq1, hr0_eq2, hr1_eq2]
            have hw0 : (1 - δ) ^ 2 * p / 2 / (Z / 2) = (1 - δ) ^ 2 * p / Z := by field_simp [hZpos.ne']
            have hw1 : δ * (1 - δ) * (1 - p) / 2 / (Z / 2) = δ * (1 - δ) * (1 - p) / Z := by field_simp [hZpos.ne']
            have hw2 : δ ^ 2 * p / 2 / (Z / 2) = δ ^ 2 * p / Z := by field_simp [hZpos.ne']
            rw [hw0, hw1, hw2]
            have hr0_pos : 0 < r0 / Z := div_pos (mul_pos (by linarith [hδ_mem.2]) (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])) hZpos
            rcases hδ_mem.1.eq_or_lt with rfl | hδpos
            · have hr10 : r1 = 0 := by dsimp only [r1]; ring
              have hZ0 : Z = p := by dsimp only [Z]; ring
              have hr00 : r0 = p := by dsimp only [r0]; ring
              rw [hr10, zero_div]
              simp [hZ0, hr00, div_self hp0.ne']
            · have hr1_pos : 0 < r1 / Z := div_pos (mul_pos hδpos (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])) hZpos
              simp only [not_le.mpr hr0_pos, not_le.mpr hr1_pos, not_le.mpr (mul_pos hr0_pos hr0_pos),
                not_le.mpr (mul_pos hr0_pos hr1_pos), not_le.mpr (mul_pos hr1_pos hr0_pos),
                not_le.mpr (mul_pos hr1_pos hr1_pos), or_self, ↓reduceIte]
              ring_nf; exact le_rfl
          · -- `(1, 0)`: `πv = p`, `πv' = 1 - p`
            have hcb := cw_fano_chiSq_bound hp0 hp1 hδ_mem.1 hδ_mem.2 p (1 - p) (by ring) (by ring)
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
            refine le_trans ?_ hcb
            unfold chiSqDivergence; rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, ProbDist.prod, ProbDist.fst, ProbDist.snd, Cu, hQ3_pmf, hfin0, hfin1]
            have hPz_val : Pz.pmf (1, 0) = ((1 - δ) ^ 2 * p + 2 * (δ * (1 - δ) * (1 - p)) + δ ^ 2 * p) / 2 := by
              classical dsimp only [Pz, Q3]; rw [map_comp_eq]; unfold ProbDist.map
              simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Q, bscQ, btFromPosteriorMeans,
                ProbDist.uniform, dsbsDist, boolSign]; ring
            have he00 : Q.pmf (false, false, 1, 0) = δ * (1 - δ) * (1 - p) / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he01 : Q.pmf (false, true, 1, 0) = δ ^ 2 * p / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he10 : Q.pmf (true, false, 1, 0) = (1 - δ) ^ 2 * p / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he11 : Q.pmf (true, true, 1, 0) = δ * (1 - δ) * (1 - p) / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            rw [he00, he01, he10, he11, hPz_val]
            set Z := (1 - δ) ^ 2 * p + 2 * (δ * (1 - δ) * (1 - p)) + δ ^ 2 * p
            set r0 := (1 - δ) * ((1 - δ) * p + δ * (1 - p))
            set r1 := δ * ((1 - δ) * (1 - p) + δ * p)
            have hZpos : 0 < Z := by dsimp only [Z]; nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1]
            have hr0_eq1 : δ * (1 - δ) * (1 - p) / 2 / (Z / 2) + (1 - δ) ^ 2 * p / 2 / (Z / 2) = r0 / Z := by
              dsimp only [r0]; field_simp [hZpos.ne']; try ring
            have hr1_eq1 : δ ^ 2 * p / 2 / (Z / 2) + δ * (1 - δ) * (1 - p) / 2 / (Z / 2) = r1 / Z := by
              dsimp only [r1]; field_simp [hZpos.ne']; try ring
            have hr0_eq2 : (1 - δ) ^ 2 * p / 2 / (Z / 2) + δ * (1 - δ) * (1 - p) / 2 / (Z / 2) = r0 / Z := by
              dsimp only [r0]; field_simp [hZpos.ne']; try ring
            have hr1_eq2 : δ * (1 - δ) * (1 - p) / 2 / (Z / 2) + δ ^ 2 * p / 2 / (Z / 2) = r1 / Z := by
              dsimp only [r1]; field_simp [hZpos.ne']; try ring
            simp only [hr0_eq1, hr1_eq1, hr0_eq2, hr1_eq2]
            have hw0 : (1 - δ) ^ 2 * p / 2 / (Z / 2) = (1 - δ) ^ 2 * p / Z := by field_simp [hZpos.ne']
            have hw1 : δ * (1 - δ) * (1 - p) / 2 / (Z / 2) = δ * (1 - δ) * (1 - p) / Z := by field_simp [hZpos.ne']
            have hw2 : δ ^ 2 * p / 2 / (Z / 2) = δ ^ 2 * p / Z := by field_simp [hZpos.ne']
            rw [hw0, hw1, hw2]
            have hr0_pos : 0 < r0 / Z := div_pos (mul_pos (by linarith [hδ_mem.2]) (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])) hZpos
            rcases hδ_mem.1.eq_or_lt with rfl | hδpos
            · have hr10 : r1 = 0 := by dsimp only [r1]; ring
              have hZ0 : Z = p := by dsimp only [Z]; ring
              have hr00 : r0 = p := by dsimp only [r0]; ring
              rw [hr10, zero_div]
              simp [hZ0, hr00, div_self hp0.ne']
            · have hr1_pos : 0 < r1 / Z := div_pos (mul_pos hδpos (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])) hZpos
              simp only [not_le.mpr hr0_pos, not_le.mpr hr1_pos, not_le.mpr (mul_pos hr0_pos hr0_pos),
                not_le.mpr (mul_pos hr0_pos hr1_pos), not_le.mpr (mul_pos hr1_pos hr0_pos),
                not_le.mpr (mul_pos hr1_pos hr1_pos), or_self, ↓reduceIte]
              ring_nf; exact le_rfl
          · -- `(1, 1)`: `πv = 1 - p`, `πv' = p`
            have hcb := cw_fano_chiSq_bound hp0 hp1 hδ_mem.1 hδ_mem.2 (1 - p) p (by ring) (by ring)
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
              (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])
            refine le_trans ?_ hcb
            unfold chiSqDivergence; rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, ProbDist.prod, ProbDist.fst, ProbDist.snd, Cu, hQ3_pmf, hfin1]
            have hPz_val : Pz.pmf (1, 1) = ((1 - δ) ^ 2 * (1 - p) + 2 * (δ * (1 - δ) * p) + δ ^ 2 * (1 - p)) / 2 := by
              classical dsimp only [Pz, Q3]; rw [map_comp_eq]; unfold ProbDist.map
              simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Q, bscQ, btFromPosteriorMeans,
                ProbDist.uniform, dsbsDist, boolSign]; ring
            have he00 : Q.pmf (false, false, 1, 1) = δ ^ 2 * (1 - p) / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he01 : Q.pmf (false, true, 1, 1) = δ * (1 - δ) * p / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he10 : Q.pmf (true, false, 1, 1) = δ * (1 - δ) * p / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            have he11 : Q.pmf (true, true, 1, 1) = (1 - δ) ^ 2 * (1 - p) / 2 := by
              simp [Q, bscQ, btFromPosteriorMeans, ProbDist.uniform, dsbsDist, boolSign]; ring
            rw [he00, he01, he10, he11, hPz_val]
            set Z := (1 - δ) ^ 2 * (1 - p) + 2 * (δ * (1 - δ) * p) + δ ^ 2 * (1 - p)
            set r0 := (1 - δ) * ((1 - δ) * (1 - p) + δ * p)
            set r1 := δ * ((1 - δ) * p + δ * (1 - p))
            have hZpos : 0 < Z := by dsimp only [Z]; nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1]
            have hr0_eq : δ * (1 - δ) * p / 2 / (Z / 2) + (1 - δ) ^ 2 * (1 - p) / 2 / (Z / 2) = r0 / Z := by
              dsimp only [r0]; field_simp [hZpos.ne']; try ring
            have hr0_eq' : (1 - δ) ^ 2 * (1 - p) / 2 / (Z / 2) + δ * (1 - δ) * p / 2 / (Z / 2) = r0 / Z := by
              dsimp only [r0]; field_simp [hZpos.ne']; try ring
            have hr1_eq : δ ^ 2 * (1 - p) / 2 / (Z / 2) + δ * (1 - δ) * p / 2 / (Z / 2) = r1 / Z := by
              dsimp only [r1]; field_simp [hZpos.ne']; try ring
            have hr1_eq' : δ * (1 - δ) * p / 2 / (Z / 2) + δ ^ 2 * (1 - p) / 2 / (Z / 2) = r1 / Z := by
              dsimp only [r1]; field_simp [hZpos.ne']; try ring
            simp only [hr0_eq, hr0_eq', hr1_eq, hr1_eq']
            have hw0 : (1 - δ) ^ 2 * (1 - p) / 2 / (Z / 2) = (1 - δ) ^ 2 * (1 - p) / Z := by field_simp [hZpos.ne']
            have hw1 : δ * (1 - δ) * p / 2 / (Z / 2) = δ * (1 - δ) * p / Z := by field_simp [hZpos.ne']
            have hw2 : δ ^ 2 * (1 - p) / 2 / (Z / 2) = δ ^ 2 * (1 - p) / Z := by field_simp [hZpos.ne']
            rw [hw0, hw1, hw2]
            have hr0_pos : 0 < r0 / Z := div_pos (mul_pos (by linarith [hδ_mem.2]) (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])) hZpos
            rcases hδ_mem.1.eq_or_lt with rfl | hδpos
            · have hr10 : r1 = 0 := by dsimp only [r1]; ring
              have hZ0 : Z = 1 - p := by dsimp only [Z]; ring
              have hr00 : r0 = 1 - p := by dsimp only [r0]; ring
              rw [hr10, zero_div]
              simp [hZ0, hr00, div_self (show 1 - p ≠ 0 by linarith)]
            · have hr1_pos : 0 < r1 / Z := div_pos (mul_pos hδpos (by nlinarith [hδ_mem.1, hδ_mem.2, hp0, hp1])) hZpos
              simp only [not_le.mpr hr0_pos, not_le.mpr hr1_pos, not_le.mpr (mul_pos hr0_pos hr0_pos),
                not_le.mpr (mul_pos hr0_pos hr1_pos), not_le.mpr (mul_pos hr1_pos hr0_pos),
                not_le.mpr (mul_pos hr1_pos hr1_pos), or_self, ↓reduceIte]
              ring_nf; exact le_rfl
      _ = (oddsRatio p - (oddsRatio p)⁻¹) ^ 2 * δ ^ 2 * (1 - δ) ^ 2 / Real.log 2 := by
          rw [← Finset.sum_mul, Pz.sum_one, one_mul]
  -- Combine lower and upper bounds
  obtain ⟨R₁, R₂, hcw, hsum⟩ := hcw_mem
  have hbdd : BddBelow { s : ℝ | ∃ R₁ R₂ : ℝ, InCWFanoRegion (dsbsDist p hp0.le (by linarith)) R₁ R₂ D D ∧ s = R₁ + R₂ } :=
    ⟨slb p D D, hcw_lb D hD0.le (by linarith [hD₁_mem.2])⟩
  have hne : { s : ℝ | ∃ R₁ R₂ : ℝ, InCWFanoRegion (dsbsDist p hp0.le (by linarith)) R₁ R₂ D D ∧ s = R₁ + R₂ }.Nonempty :=
    ⟨R₁ + R₂, R₁, R₂, hcw, rfl⟩
  unfold minSumRateCWFano
  refine ⟨le_csInf hne (hcw_lb D hD0.le (by linarith [hD₁_mem.2])), ?_⟩
  have hle_mi : sInf { s : ℝ | ∃ R₁ R₂ : ℝ, InCWFanoRegion (dsbsDist p hp0.le (by linarith)) R₁ R₂ D D ∧ s = R₁ + R₂ } ≤
      mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) := by
    rw [← hsum]; exact csInf_le hbdd ⟨R₁, R₂, hcw, rfl⟩
  have hδ2 : δ ^ 2 * (1 - δ) ^ 2 ≤ 4 * D ^ 2 := by
    have h1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith [hδ_mem.1, hδ_mem.2]
    have h2 : δ ^ 2 ≤ (2 * D) ^ 2 := pow_le_pow_left₀ hδ_mem.1 hδ_le_2D 2
    nlinarith [sq_nonneg δ]
  have hfin : (oddsRatio p - (oddsRatio p)⁻¹) ^ 2 * δ ^ 2 * (1 - δ) ^ 2 / Real.log 2 ≤
      (4 * (oddsRatio p - (oddsRatio p)⁻¹) ^ 2 / Real.log 2) * D ^ 2 := by
    rw [show (4 * (oddsRatio p - (oddsRatio p)⁻¹) ^ 2 / Real.log 2) * D ^ 2 =
        ((oddsRatio p - (oddsRatio p)⁻¹) ^ 2 * (4 * D ^ 2)) / Real.log 2 by ring]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hδ2 (sq_nonneg _)
  unfold slb
  linarith


end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
