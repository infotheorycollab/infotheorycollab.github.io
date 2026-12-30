import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.MapDecoder
import InfoTheory.PaperProofs.SlepianWolfCornerEnvelope

/-!
# Theorem 4: Exact Corner Beyond the Plain Bhattacharyya Form (`3 × 4` Source)

Formalizes Theorem 4(a)–(c) of `paper/slepian-wolf-high-rate-corner/main.tex`:
- `W_delta`: ternary-input binary-output channel with rows `(1 - δ, δ)`, `(1/2, 1/2)`, `(δ, 1 - δ)`.
- `P_3x4`: strictly positive `3 × 4` source `P'_{δ, q}(x, (y, z)) = (1/3) W_δ(y | x) P_Z(z)`.
- **Theorem 4(a)** (`thm4a_envelope_eval`, `thm4a_delta_hundredth`): wires
  `InfoTheory.PaperProofs.SlepianWolfCornerEnvelope` to `channelQuadForm (W_delta δ)` and
  `concaveEnvelope`, proving `C[f_{W_δ}](U) = d / 3` whenever `4e ≤ d`, strict gap when `4e < d`,
  and `4e < d` at `δ = 1/100`.
- **Theorem 4(c)** (`thm4c_converse`): completely self-contained zero-mean tilted Plotkin
  converse via Lemma 3 proving `E_SW(P'_{δ, q}, R₁, R₂) ≤ d / 3` for all `0 ≤ R₁ < log₂ 3`, `R₂ ≥ 0`.
- **Theorem 4(b)** (`thm4b_structured_binning`) & exact corner equality (`thm4c_exact_corner`).
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent
open InfoTheory.Known.Certificates.SlepianWolfErrorExponent
open InfoTheory.PaperProofs.SlepianWolfCornerEnvelope

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

/-- The ternary-input binary-output channel `W_δ` (`0 < δ < 1/2`). -/
noncomputable def W_delta (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : DMC (Fin 3) (Fin 2) where
  trans := fun x y =>
    match x.val, y.val with
    | 0, 0 => 1 - δ
    | 0, 1 => δ
    | 1, _ => 1 / 2
    | _, 0 => δ
    | _, _ => 1 - δ
  nonneg := fun x y => by fin_cases x <;> fin_cases y <;> simp <;> linarith
  sum_one := fun x => by
    fin_cases x <;> simp [Fin.sum_univ_two] <;> ring

lemma W_delta_pos (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ x y, 0 < (W_delta δ hδ0 hδ1).trans x y := by
  intro x y; fin_cases x <;> fin_cases y <;> simp [W_delta] <;> linarith

/-- The `3 × 4` source `P'_{δ, q}(x, (y, z)) = (1/3) W_δ(y | x) P_Z(z)`. -/
noncomputable def P_3x4 (δ q : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1 / 16) : ProbDist (Fin 3 × (Fin 2 × Fin 2)) where
  pmf := fun ⟨x, ⟨y, z⟩⟩ =>
    (1 / 3 : ℝ) * (W_delta δ hδ0 hδ1).trans x y * (if z = 1 then q else 1 - q)
  nonneg := fun ⟨x, ⟨y, z⟩⟩ => by
    have hw := (W_delta δ hδ0 hδ1).nonneg x y
    have hz : 0 ≤ (if z = 1 then q else 1 - q) := by split_ifs <;> linarith
    positivity
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin 3,
        ∑ yz : Fin 2 × Fin 2,
          (1 / 3 : ℝ) * (W_delta δ hδ0 hδ1).trans x yz.1 * (if yz.2 = 1 then q else 1 - q) = 1 / 3 := by
      intro x
      rw [Fintype.sum_prod_type]
      have hz : ∀ y : Fin 2,
          ∑ z : Fin 2, (1 / 3 : ℝ) * (W_delta δ hδ0 hδ1).trans x y * (if z = 1 then q else 1 - q) =
          (1 / 3 : ℝ) * (W_delta δ hδ0 hδ1).trans x y := fun y => by
        rw [Fin.sum_univ_two]; simp; ring
      simp_rw [hz, ← Finset.mul_sum, (W_delta δ hδ0 hδ1).sum_one x, mul_one]
    simp_rw [hinner, Fin.sum_univ_three]; norm_num

lemma P_3x4_pos (δ q : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hq0 : 0 < q) (hq1 : q < 1 / 16) :
    ∀ x yz, 0 < (P_3x4 δ q hδ0 hδ1 hq0 hq1).pmf (x, yz) := by
  rintro x ⟨y, z⟩
  have hw := W_delta_pos δ hδ0 hδ1 x y
  have hz : 0 < (if z = 1 then q else 1 - q) := by split_ifs <;> linarith
  dsimp [P_3x4]; positivity

/-- Bhattacharyya distance `d(δ) = d_{W_δ}(0, 2) = -log₂(2 √(δ (1 - δ)))`. -/
noncomputable def d_delta (δ : ℝ) : ℝ := -log2 (2 * Real.sqrt (δ * (1 - δ)))

/-- Bhattacharyya distance `e(δ) = d_{W_δ}(0, 1) = -log₂(√((1 - δ)/2) + √(δ/2))`. -/
noncomputable def e_delta (δ : ℝ) : ℝ := -log2 (Real.sqrt ((1 - δ) / 2) + Real.sqrt (δ / 2))

lemma channelBhattDist_W_delta_02 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    channelBhattDist (W_delta δ hδ0 hδ1) 0 2 = d_delta δ := by
  unfold channelBhattDist bhattCoeff d_delta W_delta
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  congr 1; rw [mul_comm (1 - δ) δ]; ring

lemma channelBhattDist_W_delta_01 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    channelBhattDist (W_delta δ hδ0 hδ1) 0 1 = e_delta δ := by
  unfold channelBhattDist bhattCoeff e_delta W_delta
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
  congr 1
  rw [show (1 - δ) * (1 / 2) = (1 - δ) / 2 by ring, show δ * (1 / 2) = δ / 2 by ring]

lemma channelBhattDist_W_delta_12 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    channelBhattDist (W_delta δ hδ0 hδ1) 1 2 = e_delta δ := by
  unfold channelBhattDist bhattCoeff e_delta W_delta
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  congr 1; rw [add_comm]
  rw [show (1 / 2) * (1 - δ) = (1 - δ) / 2 by ring, show (1 / 2) * δ = δ / 2 by ring]

lemma channelQuadForm_W_delta_eq (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (p : ProbDist (Fin 3)) :
    channelQuadForm (W_delta δ hδ0 hδ1) p =
      quadForm (d_delta δ) (e_delta δ) (p.pmf 0) (p.pmf 1) (p.pmf 2) := by
  unfold channelQuadForm quadForm
  simp only [Fin.sum_univ_three, channelBhattDist_self, mul_zero, zero_add, add_zero,
    channelBhattDist_W_delta_01, channelBhattDist_W_delta_02, channelBhattDist_W_delta_12,
    channelBhattDist_symm (W_delta δ hδ0 hδ1) 1 0,
    channelBhattDist_symm (W_delta δ hδ0 hδ1) 2 0,
    channelBhattDist_symm (W_delta δ hδ0 hδ1) 2 1]
  ring

/-- **Theorem 4(a) (Envelope evaluation):** Wiring `SlepianWolfCornerEnvelope` to
    `concaveEnvelope (channelQuadForm (W_delta δ)) ProbDist.uniform`. -/
theorem thm4a_envelope_eval (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hde : 4 * e_delta δ ≤ d_delta δ) :
    concaveEnvelope (channelQuadForm (W_delta δ hδ0 hδ1)) ProbDist.uniform = d_delta δ / 3 ∧
    channelQuadForm (W_delta δ hδ0 hδ1) ProbDist.uniform = 2 / 9 * (d_delta δ + 2 * e_delta δ) ∧
    (4 * e_delta δ < d_delta δ →
      channelQuadForm (W_delta δ hδ0 hδ1) ProbDist.uniform < d_delta δ / 3) := by
  have he_nn : 0 ≤ e_delta δ := by
    rw [← channelBhattDist_W_delta_01 δ hδ0 hδ1]
    exact channelBhattDist_nonneg _ (W_delta_pos δ hδ0 hδ1) 0 1
  have hU : ∀ x : Fin 3, (ProbDist.uniform : ProbDist (Fin 3)).pmf x = 1 / 3 := fun _ => by
    simp [ProbDist.uniform]
  refine ⟨?_, ?_, ?_⟩
  · -- Upper bound `≤ d / 3` from `SlepianWolfCornerEnvelope.envelope_le` and attainment from `envelope_attained`
    let q02 : ProbDist (Fin 3) :=
      { pmf := fun x => if x = 1 then 0 else 1 / 2
        nonneg := fun x => by split_ifs <;> norm_num
        sum_one := by simp [Fin.sum_univ_three]; norm_num }
    let q1 : ProbDist (Fin 3) :=
      { pmf := fun x => if x = 1 then 1 else 0
        nonneg := fun x => by split_ifs <;> norm_num
        sum_one := by simp [Fin.sum_univ_three] }
    have hmem : d_delta δ / 3 ∈ { v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist (Fin 3)),
        0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
        (∀ x : Fin 3, ∑ j : Fin K, lam j * (qs j).pmf x = (ProbDist.uniform : ProbDist (Fin 3)).pmf x) ∧
        v = ∑ j : Fin K, lam j * channelQuadForm (W_delta δ hδ0 hδ1) (qs j) } := by
      refine ⟨2, fun j => if j = 0 then 2 / 3 else 1 / 3, fun j => if j = 0 then q02 else q1,
        by omega, fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num, ?_, ?_⟩
      · intro x; fin_cases x <;> simp [Fin.sum_univ_two, q02, q1, ProbDist.uniform] <;> norm_num
      · simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          channelQuadForm_W_delta_eq]
        simpa [q02, q1] using (envelope_attained (d_delta δ) (e_delta δ)).symm
    have hub : ∀ v ∈ { v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist (Fin 3)),
        0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
        (∀ x : Fin 3, ∑ j : Fin K, lam j * (qs j).pmf x = (ProbDist.uniform : ProbDist (Fin 3)).pmf x) ∧
        v = ∑ j : Fin K, lam j * channelQuadForm (W_delta δ hδ0 hδ1) (qs j) }, v ≤ d_delta δ / 3 := by
      rintro v ⟨K, lam, qs, _, hlam, _, hmix, rfl⟩
      simp_rw [channelQuadForm_W_delta_eq]
      refine envelope_le Finset.univ lam (fun j => (qs j).pmf 0) (fun j => (qs j).pmf 1)
        (fun j => (qs j).pmf 2) he_nn hde (fun j _ => hlam j)
        (fun j _ => (qs j).nonneg 0) (fun j _ => (qs j).nonneg 1) (fun j _ => (qs j).nonneg 2)
        (fun j _ => by have := (qs j).sum_one; simpa [Fin.sum_univ_three] using this) ?_
      have h0 := hmix 0; have h2 := hmix 2
      simp only [hU] at h0 h2
      have hsum : ∑ j : Fin K, lam j * ((qs j).pmf 0 + (qs j).pmf 2) =
          (∑ j : Fin K, lam j * (qs j).pmf 0) + (∑ j : Fin K, lam j * (qs j).pmf 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    unfold concaveEnvelope
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨d_delta δ / 3, hub⟩ hmem)
  · rw [channelQuadForm_W_delta_eq, hU 0, hU 1, hU 2]; unfold quadForm; ring
  · intro hlt
    rw [channelQuadForm_W_delta_eq, hU 0, hU 1, hU 2]
    exact (plain_form_lt hlt).2

/-- At `δ = 1/100`, `4 e(1/100) < d(1/100)` (directly from `SlepianWolfCornerEnvelope.delta_hundredth`). -/
theorem thm4a_delta_hundredth : 4 * e_delta (1 / 100) < d_delta (1 / 100) := by
  unfold e_delta d_delta log2
  have h := delta_hundredth
  convert h using 2 <;> norm_num [Real.logb]

set_option maxHeartbeats 1600000 in
/-- **Theorem 4(c) (Self-contained zero-mean tilted Plotkin converse):**
    Whenever `4 e(δ) ≤ d(δ)`, `E_SW(P'_{δ, q}, R₁, R₂) ≤ d(δ) / 3` for all `0 ≤ R₁ < log₂ 3`
    and all `R₂ ≥ 0`, proved unconditionally via Lemma 3 without any cited external converse. -/
theorem thm4c_converse (δ q : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hq0 : 0 < q) (hq1 : q < 1 / 16)
    (hde : 4 * e_delta δ ≤ d_delta δ) {R₁ R₂ : ℝ} (hR₁_nonneg : 0 ≤ R₁) (hR₁_lt : R₁ < log2 3) :
    slepianWolfErrorExponent (P_3x4 δ q hδ0 hδ1 hq0 hq1) R₁ R₂ ≤ d_delta δ / 3 := by
  set P := P_3x4 δ q hδ0 hδ1 hq0 hq1
  set W := W_delta δ hδ0 hδ1
  have hPpos := P_3x4_pos δ q hδ0 hδ1 hq0 hq1
  have hWpos := W_delta_pos δ hδ0 hδ1
  have he_nn : 0 ≤ e_delta δ := by
    rw [← channelBhattDist_W_delta_01 δ hδ0 hδ1]
    exact channelBhattDist_nonneg W hWpos 0 1
  -- First show `ZeroRateCCConverse (condChannelYgivenX P hPpos) ProbDist.uniform` holds unconditionally!
  -- Because `Z` is independent of `(X, Y)`, `condChannelYgivenX P` has the exact same Bhattacharyya
  -- distances and tilted-mean cancellation as `W_delta`!
  set W' := condChannelYgivenX P hPpos
  have hW'_eq : ∀ x y z, W'.trans x (y, z) = W.trans x y * (if z = 1 then q else 1 - q) := by
    intro x y z
    have hpx : P.fst.pmf x = 1 / 3 := by
      change ∑ yz : Fin 2 × Fin 2, P.pmf (x, yz) = 1 / 3
      rw [Fintype.sum_prod_type]
      have hz : ∀ y' : Fin 2, ∑ z' : Fin 2,
          (1 / 3 : ℝ) * W.trans x y' * (if z' = 1 then q else 1 - q) = (1 / 3 : ℝ) * W.trans x y' := fun y' => by
        rw [Fin.sum_univ_two]; simp; ring
      change ∑ y' : Fin 2, ∑ z' : Fin 2,
          (1 / 3 : ℝ) * W.trans x y' * (if z' = 1 then q else 1 - q) = 1 / 3
      simp_rw [hz, ← Finset.mul_sum, W.sum_one x, mul_one]
    change P.pmf (x, (y, z)) / P.fst.pmf x = _
    rw [hpx]; dsimp [P, P_3x4]; ring
  have hW'_pos : ∀ x yz, 0 < W'.trans x yz := fun x yz => div_pos (hPpos x yz) (probDist_fst_pos P hPpos x)
  have hbc_eq : ∀ a b : Fin 3, bhattCoeff W' a b = bhattCoeff W a b := by
    intro a b
    unfold bhattCoeff
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [hW'_eq, if_neg h01, ↓reduceIte]
    have h1 : Real.sqrt (W.trans a y * (1 - q) * (W.trans b y * (1 - q))) =
        (1 - q) * Real.sqrt (W.trans a y * W.trans b y) := by
      have : W.trans a y * (1 - q) * (W.trans b y * (1 - q)) = (1 - q) ^ 2 * (W.trans a y * W.trans b y) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (W.trans a y * q * (W.trans b y * q)) =
        q * Real.sqrt (W.trans a y * W.trans b y) := by
      have : W.trans a y * q * (W.trans b y * q) = q ^ 2 * (W.trans a y * W.trans b y) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq0.le]
    rw [h1, h2]; ring
  have hquad_eq : ∀ p : ProbDist (Fin 3), channelQuadForm W' p = channelQuadForm W p := fun p => by
    unfold channelQuadForm channelBhattDist
    simp_rw [hbc_eq]
  -- Zero tilted mean for any constant-composition pair `(x, x')` on `W'`!
  have hmean0 : ∀ {n : ℕ} (x x' : Fin n → Fin 3),
      (∀ a : Fin 3, typeCount x a = typeCount x' a) →
      ∑ yz : Fin n → Fin 2 × Fin 2, tiltedLaw W' x x' yz * llr W' x x' yz = 0 := by
    intro n x x' htype
    let r : Fin n → (Fin 2 × Fin 2) → ℝ := fun i yzi =>
      Real.sqrt (W'.trans (x i) yzi * W'.trans (x' i) yzi) / bhattCoeff W' (x i) (x' i)
    have hr_sum : ∀ i, ∑ yzi : Fin 2 × Fin 2, r i yzi = 1 := fun i => by
      unfold r; rw [← Finset.sum_div]; exact div_self (bhattCoeff_pos W' hW'_pos (x i) (x' i)).ne'
    let muPair : Fin 3 → Fin 3 → ℝ := fun a b =>
      ∑ yzi : Fin 2 × Fin 2,
        (Real.sqrt (W'.trans a yzi * W'.trans b yzi) / bhattCoeff W' a b) * llrCoord W' a b yzi
    have hsplit : ∑ yz : Fin n → Fin 2 × Fin 2, tiltedLaw W' x x' yz * llr W' x x' yz =
        ∑ i : Fin n, muPair (x i) (x' i) := by
      unfold llr tiltedLaw; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      let g : Fin n → (Fin 2 × Fin 2) → ℝ := fun j yzj =>
        if j = i then r j yzj * llrCoord W' (x j) (x' j) yzj else r j yzj
      have hfac : ∀ yz : Fin n → Fin 2 × Fin 2,
          (∏ j : Fin n, r j (yz j)) * llrCoord W' (x i) (x' i) (yz i) = ∏ j : Fin n, g j (yz j) := fun yz => by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => r j (yz j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => g j (yz j)) (Finset.mem_univ i)]
        simp only [g, ↓reduceIte]
        have hrest : ∏ j ∈ Finset.univ.erase i, g j (yz j) = ∏ j ∈ Finset.univ.erase i, r j (yz j) :=
          Finset.prod_congr rfl fun j hj => by simp [g, Finset.ne_of_mem_erase hj]
        rw [hrest]; ring
      change ∑ yz : Fin n → Fin 2 × Fin 2, (∏ j : Fin n, r j (yz j)) * llrCoord W' (x i) (x' i) (yz i) = _
      simp_rw [hfac]
      rw [(Fintype.prod_sum g).symm,
          ← Finset.mul_prod_erase Finset.univ (fun j => ∑ yzj, g j yzj) (Finset.mem_univ i)]
      simp only [g, ↓reduceIte]
      have hones : ∏ j ∈ Finset.univ.erase i, ∑ yzj, g j yzj = 1 :=
        Finset.prod_eq_one fun j hj => by simp [g, Finset.ne_of_mem_erase hj, hr_sum j]
      rw [hones, mul_one]
    rw [hsplit]
    -- Symmetry of `muPair` on `W'`: `muPair a a = 0`, `muPair 0 2 = muPair 2 0 = 0`,
    -- `muPair 1 0 = muPair 1 2`, `muPair 0 1 = muPair 2 1 = -muPair 1 0`!
    have hmu_self : ∀ a, muPair a a = 0 := fun a =>
      Finset.sum_eq_zero fun yzi _ => by simp [llrCoord, div_self (hW'_pos a yzi).ne', log2]
    have hmu_anti : ∀ a b, muPair b a = -muPair a b := fun a b => by
      unfold muPair; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun yzi _ => ?_
      have hbc : bhattCoeff W' b a = bhattCoeff W' a b := by
        unfold bhattCoeff; refine Finset.sum_congr rfl fun u _ => by rw [mul_comm]
      have hllr : llrCoord W' b a yzi = -llrCoord W' a b yzi := by
        unfold llrCoord
        rw [log2_div (hW'_pos b yzi) (hW'_pos a yzi), log2_div (hW'_pos a yzi) (hW'_pos b yzi)]; ring
      rw [hbc, mul_comm (W'.trans b yzi), hllr]; ring
    -- Swap `y ↦ 1 - y` (i.e., `y + 1` in `Fin 2`)
    have hswap_y : ∀ a b : Fin 3, ∀ y z : Fin 2,
        W'.trans 1 (y + 1, z) = W'.trans 1 (y, z) ∧
        W'.trans 0 (y + 1, z) = W'.trans 2 (y, z) ∧
        W'.trans 2 (y + 1, z) = W'.trans 0 (y, z) := by
      intro _ _ y z
      fin_cases y <;> simp [hW'_eq, W, W_delta]
    have hmu_12 : muPair 1 2 = muPair 1 0 := by
      unfold muPair
      rw [hbc_eq 1 2, hbc_eq 1 0, show bhattCoeff W 1 2 = bhattCoeff W 1 0 by
        unfold bhattCoeff; rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [W, W_delta]; ring]
      let eSwap : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) :=
        { toFun := fun ⟨y, z⟩ => (y + 1, z)
          invFun := fun ⟨y, z⟩ => (y + 1, z)
          left_inv := fun ⟨y, z⟩ => by fin_cases y <;> rfl
          right_inv := fun ⟨y, z⟩ => by fin_cases y <;> rfl }
      rw [Fintype.sum_equiv eSwap _ (fun yz =>
        (Real.sqrt (W'.trans 1 yz * W'.trans 0 yz) / bhattCoeff W 1 0) * llrCoord W' 1 0 yz)]
      rintro ⟨y, z⟩
      dsimp only [eSwap, Equiv.coe_fn_mk, llrCoord]
      have h1 := (hswap_y 0 0 y z).1
      have h2 := (hswap_y 0 0 y z).2.1
      rw [h1, h2]
    have hmu_02 : muPair 0 2 = 0 := by
      have hsym : muPair 0 2 = muPair 2 0 := by
        unfold muPair
        rw [hbc_eq 0 2, hbc_eq 2 0, show bhattCoeff W 0 2 = bhattCoeff W 2 0 by
          unfold bhattCoeff; refine Finset.sum_congr rfl fun u _ => by rw [mul_comm]]
        let eSwap : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) :=
          { toFun := fun ⟨y, z⟩ => (y + 1, z)
            invFun := fun ⟨y, z⟩ => (y + 1, z)
            left_inv := fun ⟨y, z⟩ => by fin_cases y <;> rfl
            right_inv := fun ⟨y, z⟩ => by fin_cases y <;> rfl }
        rw [Fintype.sum_equiv eSwap _ (fun yz =>
          (Real.sqrt (W'.trans 2 yz * W'.trans 0 yz) / bhattCoeff W 2 0) * llrCoord W' 2 0 yz)]
        rintro ⟨y, z⟩
        dsimp only [eSwap, Equiv.coe_fn_mk, llrCoord]
        rw [(hswap_y 0 0 y z).2.1, (hswap_y 0 0 y z).2.2]
      have hanti := hmu_anti 0 2
      linarith
    have hmu_20 : muPair 2 0 = 0 := by rw [hmu_anti 0 2, hmu_02, neg_zero]
    -- Count `I_{1, ≠1}` equals `I_{≠1, 1}` because `typeCount x 1 = typeCount x' 1`
    let I1n := Finset.univ.filter (fun i : Fin n => x i = 1 ∧ x' i ≠ 1)
    let In1 := Finset.univ.filter (fun i : Fin n => x i ≠ 1 ∧ x' i = 1)
    let I11 := Finset.univ.filter (fun i : Fin n => x i = 1 ∧ x' i = 1)
    have hcnt : I1n.card = In1.card := by
      have h1 : typeCount x 1 = I11.card + I1n.card := by
        unfold typeCount
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hi1 hi2 =>
          (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2.2)]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          I11, I1n]; by_cases h' : x' i = 1 <;> simp [h']
      have h2 : typeCount x' 1 = I11.card + In1.card := by
        unfold typeCount
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hi1 hi2 =>
          (Finset.mem_filter.mp hi2).2.1 (Finset.mem_filter.mp hi1).2.1)]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          I11, In1]; by_cases h' : x i = 1 <;> simp [h']
      have hteq := htype 1
      omega
    have hterm : ∀ i : Fin n,
        muPair (x i) (x' i) =
        (if x i = 1 ∧ x' i ≠ 1 then muPair 1 0 else 0) +
        (if x i ≠ 1 ∧ x' i = 1 then -muPair 1 0 else 0) := fun i => by
      generalize x i = a; generalize x' i = b
      fin_cases a <;> fin_cases b <;> simp [hmu_self, hmu_02, hmu_20, hmu_12, hmu_anti 1 0, hmu_anti 1 2]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (I1n.card : ℝ) * muPair 1 0 + (In1.card : ℝ) * -muPair 1 0 = 0
    rw [hcnt]; ring
  -- Now prove `ZeroRateCCConverse W' ProbDist.uniform` via Plotkin + `quad_le_support` + Lemma 3!
  have hcc : ZeroRateCCConverse W' ProbDist.uniform := by
    constructor
    intro r hr
    have henv_eq : concaveEnvelope (channelQuadForm W') ProbDist.uniform = d_delta δ / 3 := by
      have hfun : channelQuadForm W' = channelQuadForm W := funext hquad_eq
      rw [hfun]; exact (thm4a_envelope_eval δ hδ0 hδ1 hde).1
    rw [henv_eq]
    -- Show `upperCCReliability W' U r ≤ d / 3` using `hmean0`, `exists_pair_le_plotkin`, `quad_le_support`, `lem_sym_test`
    unfold upperCCReliability
    by_cases hneS : ({ E : ℝ | ∃ (Qn : ℕ → ProbDist (Fin 3)),
        (∀ x : Fin 3, Filter.Tendsto (fun n => (Qn n).pmf x) Filter.atTop
          (nhds ((ProbDist.uniform : ProbDist (Fin 3)).pmf x))) ∧
        ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 0 < n,
          Qn n ∈ typesSet (Fin 3) hn ∧
          ccMinError W' n (Qn n) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤
            (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty
    · refine csSup_le hneS ?_
      rintro E ⟨Qn, hQn_tend, hE⟩
      by_contra hgt; push Not at hgt
      set γ := (E - d_delta δ / 3) / 4 with hγ_def
      have hγpos : 0 < γ := by linarith
      set vW := (log2 (1 / wMin W')) ^ 2
      have hd_nn : 0 ≤ d_delta δ := by linarith
      -- `(d/2) * (Qn(0) + Qn(2)) → d/3`
      have hsup_tend : Filter.Tendsto (fun n => (d_delta δ / 2) * ((Qn n).pmf 0 + (Qn n).pmf 2))
          Filter.atTop (nhds (d_delta δ / 3)) := by
        have hU0 : (ProbDist.uniform : ProbDist (Fin 3)).pmf 0 = 1 / 3 := by simp [ProbDist.uniform]
        have hU2 : (ProbDist.uniform : ProbDist (Fin 3)).pmf 2 = 1 / 3 := by simp [ProbDist.uniform]
        have hadd := (hQn_tend 0).add (hQn_tend 2)
        rw [hU0, hU2] at hadd
        have hmul := hadd.const_mul (d_delta δ / 2)
        convert hmul using 1; ring
      have hf_ev : ∀ᶠ n : ℕ in Filter.atTop,
          (d_delta δ / 2) * ((Qn n).pmf 0 + (Qn n).pmf 2) ≤ d_delta δ / 3 + γ / 2 :=
        (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hsup_tend (γ / 2) (by linarith))).mono fun n hn => by
          rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).2]
      have hM_ev : ∀ᶠ n : ℕ in Filter.atTop,
          8 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) ∧
          (1 : ℝ) / (((Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) / 2 : ℕ) : ℝ) - 1) *
            (d_delta δ / 3 + γ / 2 + 1) ≤ γ / 2 := by
        have hpow_atTop : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * r)) Filter.atTop Filter.atTop := by
          have hbase : 1 < (2 : ℝ) ^ r := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr
          exact (tendsto_pow_atTop_atTop_of_one_lt hbase).congr fun n => by
            rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
        set C := max (16 : ℝ) (4 * (d_delta δ / 3 + γ / 2 + 1) / γ + 4)
        refine (Filter.tendsto_atTop.mp hpow_atTop C).mono fun n hn => ?_
        have hceil_ge : C ≤ (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) := le_trans hn (Nat.le_ceil _)
        have h8 : 8 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) := by
          have : (8 : ℝ) ≤ (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) :=
            le_trans (by linarith [le_max_left (16 : ℝ) (4 * (d_delta δ / 3 + γ / 2 + 1) / γ + 4)]) hceil_ge
          exact_mod_cast this
        refine ⟨h8, ?_⟩
        set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
        have hhalf : (M : ℝ) / 2 - 1 ≤ ((M / 2 : ℕ) : ℝ) := by
          have : M ≤ 2 * (M / 2) + 1 := by omega
          have : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hden_ge : 2 * (d_delta δ / 3 + γ / 2 + 1) / γ ≤ ((M / 2 : ℕ) : ℝ) - 1 := by
          have hC2 := le_trans (le_max_right _ _) hceil_ge
          have hhalf2 : (4 * (d_delta δ / 3 + γ / 2 + 1) / γ) / 2 =
              2 * (d_delta δ / 3 + γ / 2 + 1) / γ := by ring
          linarith
        have hden_pos : 0 < ((M / 2 : ℕ) : ℝ) - 1 := by
          have : (4 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ M / 2)
          linarith
        rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
        have h2 := mul_le_mul_of_nonneg_left hden_ge (show (0 : ℝ) ≤ γ / 2 by linarith)
        have hcancel : (γ / 2) * (2 * (d_delta δ / 3 + γ / 2 + 1) / γ) = d_delta δ / 3 + γ / 2 + 1 := by
          field_simp [hγpos.ne']
        linarith
      have htail_ev : ∀ᶠ n : ℕ in Filter.atTop,
          1 ≤ n ∧ vW / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 / 2 ∧
          (3 + (n : ℝ) ^ ((2 : ℝ) / 3) / 2) / (n : ℝ) ≤ γ := by
        have hpow13 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
        have h1 := Filter.tendsto_atTop.mp hpow13 (max (2 * vW + 1) (max (2 / γ) (6 / γ)))
        refine (h1.and (Filter.eventually_ge_atTop 1)).mono fun n ⟨hn1, hn_ge1⟩ => ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
        refine ⟨hn_ge1, ?_, ?_⟩
        · rw [div_le_iff₀ hn13_pos]
          have : 2 * vW + 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := le_trans (le_max_left _ _) hn1
          linarith
        · have h2 : 2 / γ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn1
          have h3 : 6 / γ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn1
          have hn_ge_n13 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
            have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
            calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
              _ = (n : ℝ) := Real.rpow_one _
          have hn23_div : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) = 1 / (n : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [div_eq_div_iff hn_pos.ne' hn13_pos.ne', one_mul, ← Real.rpow_add hn_pos]; norm_num
          rw [add_div, div_div, mul_comm (2 : ℝ) (n : ℝ), ← div_div, hn23_div]
          have ha : 3 / (n : ℝ) ≤ γ / 2 := by
            rw [div_le_iff₀ hn_pos]
            have hmul := mul_le_mul_of_nonneg_left (le_trans h3 hn_ge_n13) (show (0 : ℝ) ≤ γ / 2 by linarith)
            have hcancel : (γ / 2) * (6 / γ) = 3 := by field_simp [hγpos.ne']; ring
            linarith
          have hb : 1 / (n : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ γ / 2 := by
            rw [div_div, div_le_iff₀ (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ γ by linarith)
            have hcancel : γ * (2 / γ) = 2 := by field_simp [hγpos.ne']
            linarith
          linarith
      rcases Filter.eventually_atTop.mp (hf_ev.and (hM_ev.and htail_ev)) with ⟨N, hN⟩
      obtain ⟨n, hnN, hn_pos_nat, hQn_mem, hcc_le⟩ := hE γ hγpos N
      rcases hN n hnN with ⟨hf_le, ⟨hM8, hM_ratio⟩, ⟨hn1, hvW_le, htail_le⟩⟩
      set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
      have hlow : (2 : ℝ) ^ (-(n : ℝ) * (d_delta δ / 3 + 2 * γ)) ≤ ccMinError W' n (Qn n) M := by
        have hne_code : ({ e : ℝ | ∃ (enc : Fin M → Fin n → Fin 3) (dec : (Fin n → Fin 2 × Fin 2) → Fin M),
            (∀ m : Fin M, ∀ a : Fin 3, (typeCount (enc m) a : ℝ) = (n : ℝ) * (Qn n).pmf a) ∧
            e = dmcAvgError W' n M enc dec }).Nonempty := by
          rw [typesSet, Finset.mem_image] at hQn_mem
          rcases hQn_mem with ⟨x₀, _, hx₀_eq⟩
          refine ⟨dmcAvgError W' n M (fun _ => x₀) (fun _ => ⟨0, by omega⟩),
            fun _ => x₀, fun _ => ⟨0, by omega⟩, fun _ a => ?_, rfl⟩
          have hpmf := congrArg (fun D : ProbDist (Fin 3) => D.pmf a) hx₀_eq
          change (typeCount x₀ a : ℝ) / (n : ℝ) = (Qn n).pmf a at hpmf
          rw [← hpmf]; field_simp [Nat.cast_ne_zero.mpr hn_pos_nat.ne']
        unfold ccMinError
        refine le_csInf hne_code ?_
        rintro e ⟨enc, dec, htype, rfl⟩
        let err : Fin M → ℝ := fun m =>
          ∑ yz : Fin n → Fin 2 × Fin 2, if dec yz ≠ m then (W'.power n).trans (enc m) yz else 0
        have herr_nn : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ err m := fun m _ =>
          Finset.sum_nonneg fun yz _ => by split_ifs; exact (W'.power n).nonneg _ _; exact le_rfl
        have havg_eq : dmcAvgError W' n M enc dec = (∑ m : Fin M, err m) / (M : ℝ) := by
          unfold dmcAvgError; simp [show M ≠ 0 by omega, err, div_eq_inv_mul]
        rw [havg_eq]
        obtain ⟨S', _, hS'card, hS'err⟩ :=
          exists_expurgated_subcode (Finset.univ : Finset (Fin M)) err herr_nn ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        simp only [Finset.card_univ, Fintype.card_fin] at hS'card
        by_cases hinj : Set.InjOn enc S'
        · set C' := S'.image enc
          have hC'card : C'.card = S'.card := Finset.card_image_of_injOn hinj
          have hC'2 : 2 ≤ C'.card := by omega
          obtain ⟨u, huC, v, hvC, huv, hplotkin⟩ :=
            exists_pair_le_plotkin C' hC'2 (channelBhattDist W') (channelBhattDist_self W')
          rcases Finset.mem_image.mp huC with ⟨m₁, hm₁S, rfl⟩
          rcases Finset.mem_image.mp hvC with ⟨m₂, hm₂S, rfl⟩
          have hm12 : m₁ ≠ m₂ := fun h => huv (by rw [h])
          have hml_le : mlPairError W' (enc m₁) (enc m₂) ≤ 2 * ((∑ m : Fin M, err m) / (M : ℝ)) := by
            have hp := pairwise_err_ge_mlPairError W' enc dec hm12
            have h1 := hS'err m₁ hm₁S; have h2 := hS'err m₂ hm₂S
            simp only [Finset.card_univ, Fintype.card_fin] at h1 h2; linarith
          have hsame : ∀ a : Fin 3, typeCount (enc m₁) a = typeCount (enc m₂) a := fun a => by
            have : (typeCount (enc m₁) a : ℝ) = (typeCount (enc m₂) a : ℝ) := (htype m₁ a).trans (htype m₂ a).symm
            exact_mod_cast this
          have hcheb := lem_sym_test W' hW'_pos hn1 (enc m₁) (enc m₂) (hmean0 (enc m₁) (enc m₂) hsame)
          have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
          -- Supporting line `f_{W'}(λ_j) ≤ (d/2)(λ_j(0) + λ_j(2))` from `quad_le_support`!
          have hcol_avg : ∀ a : Fin 3, ∑ j : Fin n, (colDist C' hC'ne j).pmf a = (n : ℝ) * (Qn n).pmf a := by
            intro a; unfold colDist; dsimp only; rw [← Finset.sum_div]
            have hsum_nat : ∑ j : Fin n, (C'.filter (fun x => x j = a)).card = ∑ x ∈ C', typeCount x a := by
              calc ∑ j : Fin n, (C'.filter (fun x => x j = a)).card
                  = ∑ j : Fin n, ∑ x ∈ C', if x j = a then 1 else 0 :=
                    Finset.sum_congr rfl fun j _ => by rw [Finset.sum_boole]; rfl
                _ = ∑ x ∈ C', ∑ j : Fin n, if x j = a then 1 else 0 := Finset.sum_comm
                _ = ∑ x ∈ C', typeCount x a :=
                    Finset.sum_congr rfl fun x _ => by
                      rw [Finset.sum_boole, Nat.cast_id]; unfold typeCount
                      exact congrArg Finset.card (by ext j; simp)
            have hcast : ∑ j : Fin n, ((C'.filter (fun x => x j = a)).card : ℝ) =
                ∑ x ∈ C', (typeCount x a : ℝ) := by exact_mod_cast hsum_nat
            rw [hcast]
            have hconst : ∀ x ∈ C', (typeCount x a : ℝ) = (n : ℝ) * (Qn n).pmf a := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact htype m a
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
              mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hC'ne.card_pos.ne')]
          have hsupp : ∑ j : Fin n, channelQuadForm W' (colDist C' hC'ne j) ≤
              (n : ℝ) * ((d_delta δ / 2) * ((Qn n).pmf 0 + (Qn n).pmf 2)) := by
            calc ∑ j : Fin n, channelQuadForm W' (colDist C' hC'ne j)
                ≤ ∑ j : Fin n, (d_delta δ / 2) * ((colDist C' hC'ne j).pmf 0 + (colDist C' hC'ne j).pmf 2) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [hquad_eq, channelQuadForm_W_delta_eq]
                  exact quad_le_support he_nn hde ((colDist C' hC'ne j).nonneg 0)
                    ((colDist C' hC'ne j).nonneg 1) ((colDist C' hC'ne j).nonneg 2)
                    (by have := (colDist C' hC'ne j).sum_one; simpa [Fin.sum_univ_three] using this)
              _ = (d_delta δ / 2) * ((∑ j : Fin n, (colDist C' hC'ne j).pmf 0) +
                    (∑ j : Fin n, (colDist C' hC'ne j).pmf 2)) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib]
              _ = (n : ℝ) * ((d_delta δ / 2) * ((Qn n).pmf 0 + (Qn n).pmf 2)) := by
                  rw [hcol_avg 0, hcol_avg 2]; ring
          have hC'1_pos : (0 : ℝ) < (C'.card : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (C'.card : ℝ) := by exact_mod_cast hC'2
            linarith
          have hdist_le : ∑ j : Fin n, channelBhattDist W' (enc m₁ j) (enc m₂ j) ≤
              (n : ℝ) * (d_delta δ / 3 + γ) := by
            have h1 := le_trans hplotkin (mul_le_mul_of_nonneg_left hsupp (by positivity))
            have hrat : (C'.card : ℝ) / ((C'.card : ℝ) - 1) = 1 + 1 / ((C'.card : ℝ) - 1) := by
              field_simp [hC'1_pos.ne']; ring
            have hC'ge : ((M / 2 : ℕ) : ℝ) ≤ (C'.card : ℝ) := by
              exact_mod_cast (by omega : M / 2 ≤ C'.card)
            have hM2_pos : (0 : ℝ) < ((M / 2 : ℕ) : ℝ) - 1 := by
              have : (4 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ M / 2)
              linarith
            have hinv_le : 1 / ((C'.card : ℝ) - 1) ≤ 1 / (((M / 2 : ℕ) : ℝ) - 1) :=
              one_div_le_one_div_of_le hM2_pos (by linarith)
            have hnn : 0 ≤ (d_delta δ / 2) * ((Qn n).pmf 0 + (Qn n).pmf 2) := by
              have h0 := (Qn n).nonneg 0; have h2 := (Qn n).nonneg 2; positivity
            have h2 : (C'.card : ℝ) / ((C'.card : ℝ) - 1) * ((d_delta δ / 2) * ((Qn n).pmf 0 + (Qn n).pmf 2)) ≤
                d_delta δ / 3 + γ := by
              rw [hrat, add_mul, one_mul]
              have h3 : 1 / ((C'.card : ℝ) - 1) * ((d_delta δ / 2) * ((Qn n).pmf 0 + (Qn n).pmf 2)) ≤
                  1 / (((M / 2 : ℕ) : ℝ) - 1) * (d_delta δ / 3 + γ / 2 + 1) :=
                mul_le_mul hinv_le (by linarith) hnn (by positivity)
              linarith
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hbc_ge : (2 : ℝ) ^ (-(n : ℝ) * (d_delta δ / 3 + γ)) ≤
              ∏ j : Fin n, bhattCoeff W' (enc m₁ j) (enc m₂ j) := by
            have hlog : log2 (∏ j : Fin n, bhattCoeff W' (enc m₁ j) (enc m₂ j)) =
                -∑ j : Fin n, channelBhattDist W' (enc m₁ j) (enc m₂ j) := by
              rw [log2_prod Finset.univ _ (fun j _ => bhattCoeff_pos W' hW'_pos _ _)]
              simp [channelBhattDist, Finset.sum_neg_distrib]
            rw [← two_rpow_log2 (Finset.prod_pos fun j _ => bhattCoeff_pos W' hW'_pos _ _), hlog]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          have hlow_ml : (2 : ℝ) ^ (-(n : ℝ) * (d_delta δ / 3 + 2 * γ) + 1) ≤
              mlPairError W' (enc m₁) (enc m₂) := by
            have h14 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 - vW / (n : ℝ) ^ ((1 : ℝ) / 3)) := by linarith
            have h2 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)) / 2) *
                (2 : ℝ) ^ (-(n : ℝ) * (d_delta δ / 3 + γ)) ≤ mlPairError W' (enc m₁) (enc m₂) :=
              le_trans (mul_le_mul (mul_le_mul_of_nonneg_right h14 (by positivity)) hbc_ge (by positivity) (by positivity)) hcheb
            refine le_trans ?_ h2
            rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have htail' := (div_le_iff₀ hn_pos).mp htail_le
            linarith
          have hpow_div : (2 : ℝ) ^ (-(n : ℝ) * (d_delta δ / 3 + 2 * γ)) =
              (2 : ℝ) ^ (-(n : ℝ) * (d_delta δ / 3 + 2 * γ) + 1) / 2 := by
            rw [Real.rpow_add two_pos, Real.rpow_one]; ring
          linarith
        · unfold Set.InjOn at hinj; push Not at hinj
          obtain ⟨m₁, hm₁S, m₂, hm₂S, heq, hm12⟩ := hinj
          have hp := pairwise_err_ge_mlPairError W' enc dec hm12
          have hml_half : mlPairError W' (enc m₁) (enc m₂) = 1 / 2 := by
            unfold mlPairError; rw [heq]; simp_rw [min_self, (W'.power n).sum_one, mul_one]
          have h1 := hS'err m₁ hm₁S; have h2 := hS'err m₂ hm₂S
          simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
          have havg_ge : (1 / 4 : ℝ) ≤ (∑ m : Fin M, err m) / (M : ℝ) := by linarith
          refine le_trans ?_ havg_ge
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have htail' := (div_le_iff₀ hn_pos).mp htail_le
          have hn23_nn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
          nlinarith
      have hcontra := le_trans hlow hcc_le
      have hlog := log2_le_log2 (by positivity) hcontra
      rw [log2_two_rpow, log2_two_rpow] at hlog
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hneS, Real.sSup_empty]; linarith
  -- Apply `thm1a_general_si` with our unconditionally proved `hcc`!
  have hR₁_lt' : R₁ < log2 (Fintype.card (Fin 3) : ℝ) := by simpa using hR₁_lt
  have hle := le_trans (slepianWolfErrorExponent_le_siErrorExponent P hPpos (R₂ := R₂) hR₁_nonneg hR₁_lt')
    (thm1a_general_si P hPpos hcc hR₁_nonneg hR₁_lt')
  have hhat : hatE1 P = d_delta δ / 3 := by
    rw [(lem_envelope_equiv P hPpos).1]
    have hPfst : P.fst = ProbDist.uniform := by
      cases h : P.fst with | mk pmf nn s1 =>
      simp only [ProbDist.uniform]; congr 1; funext x
      have hx : P.fst.pmf x = 1 / 3 := by
        change ∑ yz : Fin 2 × Fin 2, P.pmf (x, yz) = 1 / 3
        rw [Fintype.sum_prod_type]
        have hz : ∀ y' : Fin 2, ∑ z' : Fin 2,
            (1 / 3 : ℝ) * W.trans x y' * (if z' = 1 then q else 1 - q) = (1 / 3 : ℝ) * W.trans x y' := fun y' => by
          rw [Fin.sum_univ_two]; simp; ring
        change ∑ y' : Fin 2, ∑ z' : Fin 2,
          (1 / 3 : ℝ) * W.trans x y' * (if z' = 1 then q else 1 - q) = 1 / 3
        simp_rw [hz, ← Finset.mul_sum, W.sum_one x, mul_one]
      have hx' := congrArg (fun D : ProbDist (Fin 3) => D.pmf x) h
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      linarith
    have hkl0 : klDivergence (ProbDist.uniform : ProbDist (Fin 3)) P.fst = 0 := by
      rw [hPfst]; unfold klDivergence log2; simp
    have hfun : channelQuadForm W' = channelQuadForm W := funext hquad_eq
    rw [hkl0, zero_add, hfun, (thm4a_envelope_eval δ hδ0 hδ1 hde).1]
  linarith

/-! ### Theorem 4(b): Structured Two-Encoder Binning Achievability & Exact Corner -/

/-- Hamming weight of a Boolean vector `u : Fin n → Bool`. -/
def hammingWtBool {n : ℕ} (u : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => u i = true).card

/-- Binary entropy `h₂(p) = -p log₂ p - (1 - p) log₂(1 - p)` on `(0, 1)`. -/
noncomputable def binaryEnt (p : ℝ) : ℝ :=
  -(p * log2 p + (1 - p) * log2 (1 - p))

/-- Binomial sum identity: `(a + b)^n = ∑ u : Fin n → Bool, a^(wt u) * b^(n - wt u)`. -/
lemma sum_bool_pow_eq (n : ℕ) (a b : ℝ) :
    ∑ u : Fin n → Bool, a ^ (hammingWtBool u) * b ^ (n - hammingWtBool u) = (a + b) ^ n := by
  have hfac : ∀ u : Fin n → Bool,
      a ^ (hammingWtBool u) * b ^ (n - hammingWtBool u) = ∏ i : Fin n, if u i = true then a else b := by
    intro u
    rw [Finset.prod_ite]
    simp only [Finset.prod_const]
    congr 1
    have hcompl : (Finset.univ.filter fun i : Fin n => ¬ u i = true).card = n - hammingWtBool u := by
      have hsum : (Finset.univ.filter fun i : Fin n => u i = true).card +
          (Finset.univ.filter fun i : Fin n => ¬ u i = true).card = (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => u i = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      unfold hammingWtBool; omega
    rw [hcompl]
  simp_rw [hfac]
  rw [(Fintype.prod_sum (fun (_ : Fin n) (bi : Bool) => if bi = true then a else b)).symm]
  simp [Fintype.sum_bool]

/-- Volume bound for the binary Hamming ball: `|{u : wt(u) ≤ n p}| ≤ 2^(n h₂(p))` for `0 < p ≤ 1/2`. -/
lemma card_hammingBall_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    ((Finset.univ.filter fun u : Fin n → Bool => (hammingWtBool u : ℝ) ≤ (n : ℝ) * p).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * binaryEnt p) := by
  have hp1 : 0 < 1 - p := by linarith
  have hple : p ≤ 1 - p := by linarith
  have hterm : ∀ u ∈ Finset.univ.filter (fun u : Fin n → Bool => (hammingWtBool u : ℝ) ≤ (n : ℝ) * p),
      (2 : ℝ) ^ (-(n : ℝ) * binaryEnt p) ≤ p ^ (hammingWtBool u) * (1 - p) ^ (n - hammingWtBool u) := by
    intro u hu
    have hwt : (hammingWtBool u : ℝ) ≤ (n : ℝ) * p := (Finset.mem_filter.mp hu).2
    have hwt_le_n : hammingWtBool u ≤ n := by
      unfold hammingWtBool; exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hlhs : (2 : ℝ) ^ (-(n : ℝ) * binaryEnt p) = p ^ ((n : ℝ) * p) * (1 - p) ^ ((n : ℝ) * (1 - p)) := by
      unfold binaryEnt
      have hp_eq : p ^ ((n : ℝ) * p) = (2 : ℝ) ^ ((n : ℝ) * p * log2 p) := by
        rw [show p ^ ((n : ℝ) * p) = ((2 : ℝ) ^ log2 p) ^ ((n : ℝ) * p) by rw [two_rpow_log2 hp0],
          ← Real.rpow_mul two_pos.le]; congr 1; ring
      have hq_eq : (1 - p) ^ ((n : ℝ) * (1 - p)) = (2 : ℝ) ^ ((n : ℝ) * (1 - p) * log2 (1 - p)) := by
        rw [show (1 - p) ^ ((n : ℝ) * (1 - p)) = ((2 : ℝ) ^ log2 (1 - p)) ^ ((n : ℝ) * (1 - p)) by rw [two_rpow_log2 hp1],
          ← Real.rpow_mul two_pos.le]; congr 1; ring
      rw [hp_eq, hq_eq, ← Real.rpow_add two_pos]; congr 1; ring
    have hrhs : p ^ (hammingWtBool u) * (1 - p) ^ (n - hammingWtBool u) =
        p ^ ((hammingWtBool u : ℝ)) * (1 - p) ^ ((n : ℝ) - (hammingWtBool u : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, Nat.cast_sub hwt_le_n]
    rw [hlhs, hrhs]
    have hratio : 1 ≤ ((1 - p) / p) ^ ((n : ℝ) * p - (hammingWtBool u : ℝ)) :=
      Real.one_le_rpow ((one_le_div hp0).mpr hple) (by linarith)
    have hmul_eq : p ^ ((n : ℝ) * p) * (1 - p) ^ ((n : ℝ) * (1 - p)) *
        ((1 - p) / p) ^ ((n : ℝ) * p - (hammingWtBool u : ℝ)) =
        p ^ (hammingWtBool u : ℝ) * (1 - p) ^ ((n : ℝ) - (hammingWtBool u : ℝ)) := by
      rw [Real.div_rpow hp1.le hp0.le]
      have h1 : p ^ ((n : ℝ) * p) / p ^ ((n : ℝ) * p - (hammingWtBool u : ℝ)) = p ^ (hammingWtBool u : ℝ) := by
        rw [← Real.rpow_sub hp0]; congr 1; ring
      have h2 : (1 - p) ^ ((n : ℝ) * (1 - p)) * (1 - p) ^ ((n : ℝ) * p - (hammingWtBool u : ℝ)) =
          (1 - p) ^ ((n : ℝ) - (hammingWtBool u : ℝ)) := by
        rw [← Real.rpow_add hp1]; congr 1; ring
      calc p ^ ((n : ℝ) * p) * (1 - p) ^ ((n : ℝ) * (1 - p)) *
            ((1 - p) ^ ((n : ℝ) * p - (hammingWtBool u : ℝ)) / p ^ ((n : ℝ) * p - (hammingWtBool u : ℝ)))
          = (p ^ ((n : ℝ) * p) / p ^ ((n : ℝ) * p - (hammingWtBool u : ℝ))) *
            ((1 - p) ^ ((n : ℝ) * (1 - p)) * (1 - p) ^ ((n : ℝ) * p - (hammingWtBool u : ℝ))) := by ring
        _ = _ := by rw [h1, h2]
    have hpos : 0 < p ^ ((n : ℝ) * p) * (1 - p) ^ ((n : ℝ) * (1 - p)) := by positivity
    nlinarith
  have hsum_le : ((Finset.univ.filter fun u : Fin n → Bool => (hammingWtBool u : ℝ) ≤ (n : ℝ) * p).card : ℝ) *
      (2 : ℝ) ^ (-(n : ℝ) * binaryEnt p) ≤ 1 := by
    calc _ = ∑ _u ∈ Finset.univ.filter (fun u : Fin n → Bool => (hammingWtBool u : ℝ) ≤ (n : ℝ) * p),
              (2 : ℝ) ^ (-(n : ℝ) * binaryEnt p) := by simp
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => (hammingWtBool u : ℝ) ≤ (n : ℝ) * p),
            p ^ (hammingWtBool u) * (1 - p) ^ (n - hammingWtBool u) := Finset.sum_le_sum hterm
      _ ≤ ∑ u : Fin n → Bool, p ^ (hammingWtBool u) * (1 - p) ^ (n - hammingWtBool u) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = (p + (1 - p)) ^ n := sum_bool_pow_eq n p (1 - p)
      _ = 1 := by simp
  have hmul := mul_le_mul_of_nonneg_right hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEnt p))
  rw [mul_assoc, ← Real.rpow_add two_pos, show -(n : ℝ) * binaryEnt p + (n : ℝ) * binaryEnt p = 0 by ring,
    Real.rpow_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Exact Chernoff upper tail bound: `P(Bin(n, q) > n α) ≤ 2^(-n D₂(α ‖ q))` for `0 < q < α < 1`. -/
lemma chernoff_bernoulli_upper {n : ℕ} {q α : ℝ} (hq0 : 0 < q) (hq_lt : q < α) (hα1 : α < 1) :
    (∑ u ∈ Finset.univ.filter fun u : Fin n → Bool => (n : ℝ) * α < (hammingWtBool u : ℝ),
      q ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u)) ≤
      (2 : ℝ) ^ (-(n : ℝ) * binaryKL α q) := by
  have hq1 : 0 < 1 - q := by linarith
  have hα0 : 0 < α := by linarith
  have h1α : 0 < 1 - α := by linarith
  set t := (α * (1 - q)) / ((1 - α) * q)
  have ht_gt1 : 1 < t := by
    dsimp [t]; rw [one_lt_div (by positivity)]; nlinarith
  have ht_pos : 0 < t := by linarith
  have hterm : ∀ u ∈ Finset.univ.filter (fun u : Fin n → Bool => (n : ℝ) * α < (hammingWtBool u : ℝ)),
      q ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u) ≤
        t ^ (-(n : ℝ) * α) * ((q * t) ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u)) := by
    intro u hu
    have hgt : (n : ℝ) * α < (hammingWtBool u : ℝ) := (Finset.mem_filter.mp hu).2
    have h1 : 1 ≤ t ^ (-(n : ℝ) * α) * t ^ (hammingWtBool u) := by
      rw [← Real.rpow_natCast t (hammingWtBool u), ← Real.rpow_add ht_pos]
      exact Real.one_le_rpow ht_gt1.le (by linarith)
    rw [mul_pow]
    have hnn : 0 ≤ q ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u) := by positivity
    calc q ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u)
        = (q ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u)) * 1 := (mul_one _).symm
      _ ≤ (q ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u)) * (t ^ (-(n : ℝ) * α) * t ^ (hammingWtBool u)) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = t ^ (-(n : ℝ) * α) * (q ^ (hammingWtBool u) * t ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u)) := by ring
  have hsum_mgf : q * t + (1 - q) = (1 - q) / (1 - α) := by
    dsimp [t]; field_simp [hq0.ne', h1α.ne']; ring
  calc (∑ u ∈ Finset.univ.filter fun u : Fin n → Bool => (n : ℝ) * α < (hammingWtBool u : ℝ),
        q ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u))
      ≤ ∑ u ∈ Finset.univ.filter fun u : Fin n → Bool => (n : ℝ) * α < (hammingWtBool u : ℝ),
          t ^ (-(n : ℝ) * α) * ((q * t) ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ u : Fin n → Bool,
          t ^ (-(n : ℝ) * α) * ((q * t) ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = t ^ (-(n : ℝ) * α) * (q * t + (1 - q)) ^ n := by
        rw [← Finset.mul_sum, sum_bool_pow_eq]
    _ = (2 : ℝ) ^ (-(n : ℝ) * binaryKL α q) := by
        rw [hsum_mgf, ← Real.rpow_natCast]
        have hlhs_pos : 0 < t ^ (-(n : ℝ) * α) * ((1 - q) / (1 - α)) ^ (n : ℝ) := by positivity
        rw [← two_rpow_log2 hlhs_pos]
        congr 1
        rw [log2_mul (by positivity) (by positivity), log2_rpow ht_pos, log2_rpow (by positivity)]
        unfold binaryKL
        have ht_log : log2 t = log2 (α / q) - log2 ((1 - α) / (1 - q)) := by
          have hteq : t = (α / q) / ((1 - α) / (1 - q)) := by dsimp [t]; field_simp [hq0.ne', hq1.ne', h1α.ne']
          rw [hteq, log2_div (by positivity) (by positivity)]
        have hq_log : log2 ((1 - q) / (1 - α)) = -log2 ((1 - α) / (1 - q)) := by
          have : (1 - q) / (1 - α) = ((1 - α) / (1 - q))⁻¹ := by field_simp [hq1.ne', h1α.ne']
          rw [this]; unfold log2; rw [Real.log_inv, neg_div]
        rw [ht_log, hq_log]; ring

/-- Quadratic binomial tail bound: `C(n, j) · 2^(n - j) ≤ 3^n · 2^(-2 n (j/n - 1/3)^2)`. -/
lemma choose_mul_two_pow_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (Nat.choose n j : ℝ) * (2 : ℝ) ^ (n - j) ≤
      (3 : ℝ) ^ n * (2 : ℝ) ^ (-2 * (n : ℝ) * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  suffices h : (Nat.choose n j : ℝ) * (1 / 3 : ℝ) ^ j * (2 / 3 : ℝ) ^ (n - j) ≤
      (2 : ℝ) ^ (-2 * (n : ℝ) * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2) by
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n)
    have hEq : (3 : ℝ) ^ n * ((Nat.choose n j : ℝ) * (1 / 3 : ℝ) ^ j * (2 / 3 : ℝ) ^ (n - j)) =
        (Nat.choose n j : ℝ) * (2 : ℝ) ^ (n - j) := by
      have h3n : (3 : ℝ) ^ n = (3 : ℝ) ^ j * (3 : ℝ) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hj]
      rw [h3n, div_pow, div_pow, one_pow]; field_simp
    linarith
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
      Nat.cast_zero, zero_div, zero_sub, neg_sq]
    have h23 : (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (-2 * ((1 / 3 : ℝ) ^ 2)) := by
      have h9 : ((2 / 3 : ℝ) ^ (9 : ℕ)) ≤ ((2 : ℝ) ^ (-2 * ((1 / 3 : ℝ) ^ 2))) ^ (9 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : (9 : ℕ) ≠ 0) (by positivity) h9
    calc (2 / 3 : ℝ) ^ n ≤ ((2 : ℝ) ^ (-2 * (1 / 3 : ℝ) ^ 2)) ^ n := pow_le_pow_left₀ (by positivity) h23 n
      _ = (2 : ℝ) ^ (-2 * (n : ℝ) * (1 / 3 : ℝ) ^ 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  · by_cases hjn : j = n
    · subst hjn
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
        div_self hn_pos.ne']
      have h13 : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-2 * ((1 - 1 / 3 : ℝ) ^ 2)) := by
        have h9 : ((1 / 3 : ℝ) ^ (9 : ℕ)) ≤ ((2 : ℝ) ^ (-2 * ((1 - 1 / 3 : ℝ) ^ 2))) ^ (9 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : (9 : ℕ) ≠ 0) (by positivity) h9
      calc (1 / 3 : ℝ) ^ j ≤ ((2 : ℝ) ^ (-2 * (1 - 1 / 3 : ℝ) ^ 2)) ^ j := pow_le_pow_left₀ (by positivity) h13 j
        _ = (2 : ℝ) ^ (-2 * (j : ℝ) * (1 - 1 / 3 : ℝ) ^ 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    · set w := (j : ℝ) / (n : ℝ)
      have hw0 : 0 < w := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hn_pos
      have hw1 : w < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (lt_of_le_of_ne hj hjn))
      have h1w : 0 < 1 - w := by linarith
      have hbin : (Nat.choose n j : ℝ) * w ^ j * (1 - w) ^ (n - j) ≤ 1 := by
        have h1 := add_pow w (1 - w) n
        rw [show w + (1 - w) = 1 by ring, one_pow] at h1
        have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        have hle := Finset.single_le_sum (f := fun i => w ^ i * (1 - w) ^ (n - i) * (Nat.choose n i : ℝ))
          (fun i _ => by positivity) hmem
        rw [← h1] at hle
        linarith [show (Nat.choose n j : ℝ) * w ^ j * (1 - w) ^ (n - j) = w ^ j * (1 - w) ^ (n - j) * (Nat.choose n j : ℝ) by ring]
      have hkl_le : (Nat.choose n j : ℝ) * (1 / 3 : ℝ) ^ j * (2 / 3 : ℝ) ^ (n - j) ≤
          (2 : ℝ) ^ (-(n : ℝ) * binaryKL w (1 / 3)) := by
        have hfac : ((1 / 3 : ℝ) / w) ^ j * ((2 / 3 : ℝ) / (1 - w)) ^ (n - j) =
            (2 : ℝ) ^ (-(n : ℝ) * binaryKL w (1 / 3)) := by
          have h1pos : 0 < (1 / 3 : ℝ) / w := by positivity
          have h2pos : 0 < (2 / 3 : ℝ) / (1 - w) := by positivity
          have hpos : 0 < ((1 / 3 : ℝ) / w) ^ j * ((2 / 3 : ℝ) / (1 - w)) ^ (n - j) :=
            mul_pos (pow_pos h1pos _) (pow_pos h2pos _)
          rw [← two_rpow_log2 hpos]; congr 1
          rw [log2_mul (pow_pos h1pos _) (pow_pos h2pos _), ← Real.rpow_natCast, ← Real.rpow_natCast,
            log2_rpow h1pos, log2_rpow h2pos]
          unfold binaryKL
          have h1 : log2 ((1 / 3 : ℝ) / w) = -log2 (w / (1 / 3 : ℝ)) := by
            have : (1 / 3 : ℝ) / w = (w / (1 / 3 : ℝ))⁻¹ := by field_simp [hw0.ne']
            rw [this]; unfold log2; rw [Real.log_inv, neg_div]
          have h2 : log2 ((2 / 3 : ℝ) / (1 - w)) = -log2 ((1 - w) / (1 - 1 / 3 : ℝ)) := by
            have : (2 / 3 : ℝ) / (1 - w) = ((1 - w) / (1 - 1 / 3 : ℝ))⁻¹ := by field_simp [h1w.ne']; norm_num
            rw [this]; unfold log2; rw [Real.log_inv, neg_div]
          rw [h1, h2, Nat.cast_sub hj]
          have hj_eq : (j : ℝ) = (n : ℝ) * w := by dsimp [w]; field_simp [hn_pos.ne']
          rw [hj_eq]; ring
        rw [← hfac]
        have hEq : (Nat.choose n j : ℝ) * (1 / 3 : ℝ) ^ j * (2 / 3 : ℝ) ^ (n - j) =
            ((Nat.choose n j : ℝ) * w ^ j * (1 - w) ^ (n - j)) *
              (((1 / 3 : ℝ) / w) ^ j * ((2 / 3 : ℝ) / (1 - w)) ^ (n - j)) := by
          simp_rw [div_pow]; field_simp [hw0.ne', h1w.ne']
        rw [hEq]
        calc _ ≤ 1 * (((1 / 3 : ℝ) / w) ^ j * ((2 / 3 : ℝ) / (1 - w)) ^ (n - j)) :=
              mul_le_mul_of_nonneg_right hbin (by positivity)
          _ = _ := one_mul _
      have hpinsker : 2 * (w - 1 / 3) ^ 2 ≤ binaryKL w (1 / 3) := by
        let Pw : ProbDist (Fin 2) :=
          { pmf := fun i => if i = 0 then w else 1 - w
            nonneg := fun i => by fin_cases i <;> simp <;> linarith
            sum_one := by simp [Fin.sum_univ_two] }
        let P3 : ProbDist (Fin 2) :=
          { pmf := fun i => if i = 0 then 1 / 3 else 2 / 3
            nonneg := fun i => by fin_cases i <;> norm_num
            sum_one := by simp [Fin.sum_univ_two]; norm_num }
        have hp := InfoTheory.Bridge.pinsker_inequality Pw P3 (fun i hi => by
          fin_cases i <;> simp [P3] at hi)
        have hkl_eq : klDivergence Pw P3 = binaryKL w (1 / 3) := by
          unfold klDivergence binaryKL
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [Fin.sum_univ_two, Pw, P3, ↓reduceIte, if_neg h10, if_neg (not_le.mpr hw0), if_neg (not_le.mpr h1w)]
          rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num]
        have htv_eq : tvDistance Pw P3 = |w - 1 / 3| := by
          unfold tvDistance
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [Fin.sum_univ_two, Pw, P3, ↓reduceIte, if_neg h10]
          have hsub : (1 - w) - (2 / 3 : ℝ) = -(w - 1 / 3) := by ring
          rw [hsub, abs_neg]; ring
        rw [hkl_eq, htv_eq, sq_abs] at hp
        have hln2_le1 : Real.log 2 ≤ 1 :=
          (Real.log_le_iff_le_exp two_pos).mpr (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
        have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hkl_nn : 0 ≤ binaryKL w (1 / 3) := by nlinarith [sq_nonneg (w - 1 / 3)]
        nlinarith
      refine le_trans hkl_le (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      nlinarith

/-- Existence of a binary parity-check matrix `H : Fin s → Fin m → ZMod 2` with
    `|ker H \ {0}| ≤ 2 · 2^(m - s)` and minimum kernel Hamming weight `≥ Δ`. -/
lemma exists_good_parity_check {m s Δ : ℕ} (hs : s ≤ m)
    (hball : ((Finset.univ.filter fun c : Fin m → ZMod 2 =>
      c ≠ 0 ∧ (Finset.univ.filter fun i => c i = 1).card < Δ).card : ℝ) ≤ (2 : ℝ) ^ s / 4) :
    ∃ H : Fin s → Fin m → ZMod 2,
      ((Finset.univ.filter fun c : Fin m → ZMod 2 => c ≠ 0 ∧ ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card : ℝ) ≤
        2 * (2 : ℝ) ^ (m - s) ∧
      ∀ c : Fin m → ZMod 2, c ≠ 0 → (∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0) →
        Δ ≤ (Finset.univ.filter fun i => c i = 1).card := by
  have hfiber : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      (Finset.univ.filter fun H : Fin s → Fin m → ZMod 2 => ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card * 2 ^ s =
        Fintype.card (Fin s → Fin m → ZMod 2) := by
    intro c hc
    have hex : ∃ i₀ : Fin m, c i₀ ≠ 0 := by by_contra hall; push Not at hall; exact hc (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hci0 : c i₀ = 1 := by
      rcases h : c i₀ with ⟨v, hv⟩
      interval_cases v
      · exact absurd h hi₀
      · rfl
    let Φ : (Fin s → Fin m → ZMod 2) → (Fin s → ZMod 2) × (Fin s → {i : Fin m // i ≠ i₀} → ZMod 2) :=
      fun H => (fun r => ∑ i : Fin m, H r i * c i, fun r i => H r i.val)
    let Ψ : (Fin s → ZMod 2) × (Fin s → {i : Fin m // i ≠ i₀} → ZMod 2) → (Fin s → Fin m → ZMod 2) :=
      fun ⟨syn, rest⟩ r i =>
        if h : i = i₀ then syn r - ∑ k : {k : Fin m // k ≠ i₀}, rest r k * c k.val
        else rest r ⟨i, h⟩
    have hsplit : ∀ (f : Fin m → ZMod 2), ∑ i : Fin m, f i = f i₀ + ∑ k : {k : Fin m // k ≠ i₀}, f k.val := fun f => by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]; congr 1
      let eSub : {k : Fin m // k ≠ i₀} ≃ {k : Fin m // k ∈ Finset.univ.erase i₀} :=
        { toFun := fun ⟨k, hk⟩ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
          invFun := fun ⟨k, hk⟩ => ⟨k, (Finset.mem_erase.mp hk).1⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Finset.sum_coe_sort (Finset.univ.erase i₀) f]
      exact (Fintype.sum_equiv eSub (fun k => f k.val) (fun k => f k.val) (fun _ => rfl)).symm
    let eH : (Fin s → Fin m → ZMod 2) ≃ (Fin s → ZMod 2) × (Fin s → {i : Fin m // i ≠ i₀} → ZMod 2) :=
      { toFun := Φ
        invFun := Ψ
        left_inv := fun H => by
          funext r i; dsimp only [Φ, Ψ]
          split_ifs with h
          · subst h; rw [hsplit, hci0, mul_one]; exact add_sub_cancel_right _ _
          · rfl
        right_inv := fun ⟨syn, rest⟩ => by
          apply Prod.ext
          · funext r; dsimp only [Φ, Ψ]; rw [hsplit, dif_pos rfl, hci0, mul_one]
            have hrest : ∀ k : {k : Fin m // k ≠ i₀},
                (if h : k.val = i₀ then syn r - ∑ k', rest r k' * c k'.val else rest r ⟨k.val, h⟩) * c k.val =
                rest r k * c k.val := fun k => by rw [dif_neg k.2]
            simp_rw [hrest]; exact sub_add_cancel _ _
          · funext r ⟨k, hk⟩; dsimp only [Φ, Ψ]; rw [dif_neg hk] }
    have hcard_tot : Fintype.card (Fin s → Fin m → ZMod 2) =
        2 ^ s * Fintype.card (Fin s → {i : Fin m // i ≠ i₀} → ZMod 2) := by
      rw [Fintype.card_congr eH, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hcard_f : (Finset.univ.filter fun H : Fin s → Fin m → ZMod 2 => ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card =
        Fintype.card (Fin s → {i : Fin m // i ≠ i₀} → ZMod 2) := by
      have hbij : (Finset.univ.filter fun H : Fin s → Fin m → ZMod 2 => ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card =
          (Finset.univ : Finset (Fin s → {i : Fin m // i ≠ i₀} → ZMod 2)).card := by
        refine Finset.card_bij (fun H _ => (eH H).2) (fun _ _ => Finset.mem_univ _)
          (fun H₁ hH₁ H₂ hH₂ heq => eH.injective (Prod.ext (funext fun r =>
            (Finset.mem_filter.mp hH₁).2 r |>.trans ((Finset.mem_filter.mp hH₂).2 r).symm) heq))
          (fun rest _ => ⟨eH.symm (0, rest), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
            have := congrFun (congrArg Prod.fst (eH.apply_symm_apply (0, rest))) r; exact this⟩,
            congrArg Prod.snd (eH.apply_symm_apply (0, rest))⟩)
      simpa [Finset.card_univ] using hbij
    rw [hcard_f, hcard_tot]; ring
  set tot := (Fintype.card (Fin s → Fin m → ZMod 2) : ℝ)
  have htot_pos : 0 < tot := Nat.cast_pos.mpr Fintype.card_pos
  let kerNz : (Fin s → Fin m → ZMod 2) → Finset (Fin m → ZMod 2) := fun H =>
    Finset.univ.filter fun c => c ≠ 0 ∧ ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0
  let BadSize : Finset (Fin s → Fin m → ZMod 2) :=
    Finset.univ.filter fun H => 2 * (2 : ℝ) ^ (m - s) < ((kerNz H).card : ℝ)
  let LowWt : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter fun c => c ≠ 0 ∧ (Finset.univ.filter fun i => c i = 1).card < Δ
  let BadWt : Finset (Fin s → Fin m → ZMod 2) :=
    LowWt.biUnion fun c => Finset.univ.filter fun H => ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0
  have hsum_ker : (∑ H : Fin s → Fin m → ZMod 2, ((kerNz H).card : ℝ)) < tot * (2 : ℝ) ^ (m - s) := by
    have hswap : (∑ H : Fin s → Fin m → ZMod 2, (kerNz H).card) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin m → ZMod 2 => c ≠ 0),
          (Finset.univ.filter fun H : Fin s → Fin m → ZMod 2 => ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card := by
      simp_rw [kerNz, Finset.card_eq_sum_ones]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c ≠ 0 <;> simp [hc]
    have hreal : (∑ H : Fin s → Fin m → ZMod 2, ((kerNz H).card : ℝ)) * (2 : ℝ) ^ s =
        ((Finset.univ.filter (fun c : Fin m → ZMod 2 => c ≠ 0)).card : ℝ) * tot := by
      rw [← Nat.cast_sum, hswap, Nat.cast_sum, Finset.sum_mul]
      have hterm : ∀ c ∈ Finset.univ.filter (fun c : Fin m → ZMod 2 => c ≠ 0),
          ((Finset.univ.filter fun H : Fin s → Fin m → ZMod 2 => ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card : ℝ) *
            (2 : ℝ) ^ s = tot := fun c hc => by
        dsimp only [tot]; exact_mod_cast hfiber c (Finset.mem_filter.mp hc).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hnz_lt : ((Finset.univ.filter (fun c : Fin m → ZMod 2 => c ≠ 0)).card : ℝ) < (2 : ℝ) ^ m := by
      have hcard_nz : (Finset.univ.filter (fun c : Fin m → ZMod 2 => c ≠ 0)).card < Fintype.card (Fin m → ZMod 2) := by
        refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub => ?_⟩
        have h0 := hsub (Finset.mem_univ (0 : Fin m → ZMod 2))
        exact (Finset.mem_filter.mp h0).2 rfl
      have h2m : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [Fintype.card_fun, ZMod.card]
      rw [h2m] at hcard_nz; exact_mod_cast hcard_nz
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - s) * (2 : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    have hlt : (∑ H : Fin s → Fin m → ZMod 2, ((kerNz H).card : ℝ)) * (2 : ℝ) ^ s <
        tot * (2 : ℝ) ^ (m - s) * (2 : ℝ) ^ s := by
      rw [hreal]; nlinarith
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  have hBadSize_lt : (BadSize.card : ℝ) < tot / 2 := by
    by_cases hne : BadSize.Nonempty
    · have hgt : (BadSize.card : ℝ) * (2 * (2 : ℝ) ^ (m - s)) <
          ∑ H ∈ BadSize, ((kerNz H).card : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_lt_sum_of_nonempty hne fun H hH => (Finset.mem_filter.mp hH).2
      have hle : ∑ H ∈ BadSize, ((kerNz H).card : ℝ) ≤ ∑ H : Fin s → Fin m → ZMod 2, ((kerNz H).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - s) := by positivity
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; linarith
  have hBadWt_le : (BadWt.card : ℝ) ≤ tot / 4 := by
    have hnat : BadWt.card ≤ ∑ c ∈ LowWt,
        (Finset.univ.filter fun H : Fin s → Fin m → ZMod 2 => ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card :=
      Finset.card_biUnion_le
    have hcast : (BadWt.card : ℝ) ≤ ∑ c ∈ LowWt,
        ((Finset.univ.filter fun H : Fin s → Fin m → ZMod 2 => ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card : ℝ) := by
      exact_mod_cast hnat
    have hmul : (BadWt.card : ℝ) * (2 : ℝ) ^ s ≤ (LowWt.card : ℝ) * tot := by
      calc (BadWt.card : ℝ) * (2 : ℝ) ^ s
          ≤ (∑ c ∈ LowWt, ((Finset.univ.filter fun H : Fin s → Fin m → ZMod 2 =>
              ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card : ℝ)) * (2 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = ∑ c ∈ LowWt, (((Finset.univ.filter fun H : Fin s → Fin m → ZMod 2 =>
              ∀ r : Fin s, ∑ i : Fin m, H r i * c i = 0).card : ℝ) * (2 : ℝ) ^ s) := Finset.sum_mul _ _ _
        _ = ∑ _c ∈ LowWt, tot := Finset.sum_congr rfl fun c hc => by
            dsimp only [tot]; exact_mod_cast hfiber c (Finset.mem_filter.mp hc).2.1
        _ = (LowWt.card : ℝ) * tot := by simp
    have h1 : (LowWt.card : ℝ) * tot ≤ ((2 : ℝ) ^ s / 4) * tot :=
      mul_le_mul_of_nonneg_right hball htot_pos.le
    have h2 : (BadWt.card : ℝ) * (2 : ℝ) ^ s ≤ (tot / 4) * (2 : ℝ) ^ s := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hexH : ∃ H : Fin s → Fin m → ZMod 2, H ∉ BadSize ∪ BadWt := by
    by_contra hall; push Not at hall
    have hle : Fintype.card (Fin s → Fin m → ZMod 2) ≤ (BadSize ∪ BadWt).card := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (fun H _ => hall H)
    have hreal : tot ≤ (BadSize.card : ℝ) + (BadWt.card : ℝ) := by
      have : Fintype.card (Fin s → Fin m → ZMod 2) ≤ BadSize.card + BadWt.card :=
        le_trans hle (Finset.card_union_le _ _)
      dsimp only [tot]; exact_mod_cast this
    linarith
  obtain ⟨H, hH⟩ := hexH
  refine ⟨H, ?_, ?_⟩
  · have hnot : H ∉ BadSize := fun h => hH (Finset.mem_union_left _ h)
    by_contra hgt; push Not at hgt
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  · intro c hc hker
    by_contra hlt; push Not at hlt
    exact hH (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hlt⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker⟩⟩))

private lemma fin3_eq_of_ne_one_of_eq_two (a b : Fin 3) (ha : a ≠ 1) (hb : b ≠ 1)
    (heq : (if b = 2 then (1 : ZMod 2) else 0) = (if a = 2 then (1 : ZMod 2) else 0)) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

set_option maxHeartbeats 3200000 in
/-- **Theorem 4(b) (Fixed-`R₂ = 3/2`, finite-`ε` structured two-encoder binning bound on `P'_{δ,q}`):**
    For `0 < δ < 1/2`, `0 < q < 1/16`, and every `0 < ε ≤ 1/100`,
    `min (D₂(1/16 ‖ q)) (d(δ) * (2/3 - √ε) * h₂⁻¹(1 - 2ε) - ε) ≤ E_SW(P'_{δ,q}, log₂ 3 - ε, 3/2)`. -/
theorem thm4b_structured_binning_finite (δ q : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hq0 : 0 < q) (hq1 : q < 1 / 16)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le_100 : ε ≤ 1 / 100) :
    min (binaryKL (1 / 16) q)
      (d_delta δ * (2 / 3 - Real.sqrt ε) * invBinaryEntropy (1 - 2 * ε) - ε) ≤
      slepianWolfErrorExponent (P_3x4 δ q hδ0 hδ1 hq0 hq1) (log2 3 - ε) (3 / 2) := by
  let P := P_3x4 δ q hδ0 hδ1 hq0 hq1
  let W := W_delta δ hδ0 hδ1
  have hPpos : ∀ x yz, 0 < P.pmf (x, yz) := fun x yz => P_3x4_pos δ q hδ0 hδ1 hq0 hq1 x yz
  have hd_pos : 0 < d_delta δ := by
    unfold d_delta
    have h1δ : 0 < 1 - δ := by linarith
    have hlt : 2 * Real.sqrt (δ * (1 - δ)) < 1 := by
      have hsq : (2 * Real.sqrt (δ * (1 - δ))) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg (δ * (1 - δ))]
    have hpos : 0 < 2 * Real.sqrt (δ * (1 - δ)) := by positivity
    have hlog : log2 (2 * Real.sqrt (δ * (1 - δ))) < 0 := by
      unfold log2; exact div_neg_of_neg_of_pos (Real.log_neg hpos hlt) (Real.log_pos one_lt_two)
    linarith
  have hh2_16 : binaryEnt (1 / 16) < 1 / 2 := by
    unfold binaryEnt
    have hlog16 : log2 (1 / 16 : ℝ) = -4 := by
      have : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by norm_num
      rw [this, log2_two_rpow]
    have hlog15 : -log2 (15 / 16 : ℝ) ≤ 1 / (15 * Real.log 2) := by
      have h1 : -log2 (15 / 16 : ℝ) = Real.log (16 / 15 : ℝ) / Real.log 2 := by
        unfold log2; rw [← neg_div, ← Real.log_inv]; norm_num
      rw [h1]
      have hle : Real.log (16 / 15 : ℝ) ≤ 1 / 15 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
        linarith
      exact div_le_div_of_nonneg_right hle (Real.log_pos one_lt_two).le |>.trans (by
        rw [div_div, mul_comm])
    have hln2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt two_pos]
      have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2)) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2) : ℝ) ≠ 0)]
      rw [Real.exp_neg, ← one_div] at h1
      have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
      have := (lt_div_iff₀ hpos).mp h1; linarith
    have hbound : (15 / 16 : ℝ) * (-log2 (15 / 16 : ℝ)) < 1 / 8 := by
      calc (15 / 16 : ℝ) * (-log2 (15 / 16 : ℝ))
          ≤ (15 / 16 : ℝ) * (1 / (15 * Real.log 2)) := mul_le_mul_of_nonneg_left hlog15 (by norm_num)
        _ = 1 / (16 * Real.log 2) := by field_simp [hln2_gt.ne']
        _ < 1 / (16 * (1 / 2)) := div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
        _ = 1 / 8 := by norm_num
    rw [hlog16]
    have : 1 - (1 / 16 : ℝ) = 15 / 16 := by norm_num
    rw [this]; linarith
  set α := invBinaryEntropy (1 - 2 * ε)
  have h12ε_mem : 1 - 2 * ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hα_mem := invBinaryEntropy_mem_Icc h12ε_mem.1 h12ε_mem.2
  have hbh_α : binaryEntropy α = 1 - 2 * ε := binaryEntropy_invBinaryEntropy h12ε_mem.1 h12ε_mem.2
  have hα0 : 0 < α := by
    by_contra hle; push Not at hle
    have hα_eq0 : α = 0 := le_antisymm hle hα_mem.1
    rw [hα_eq0] at hbh_α
    have h0 : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP; simp [log2]
    linarith
  have hα_lt_half : α < 1 / 2 := by
    by_contra hge; push Not at hge
    have hα_eq : α = 1 / 2 := le_antisymm hα_mem.2 hge
    rw [hα_eq] at hbh_α
    have hhalf : binaryEntropy (1 / 2) = 1 := by
      unfold binaryEntropy negPLogP
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      have hlog : log2 (1 / 2 : ℝ) = -1 := by
        have : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        rw [this, log2_two_rpow]
      rw [h12, if_neg (by norm_num), hlog]; ring
    linarith
  have hbinaryEnt_eq : binaryEnt α = 1 - 2 * ε := by
    have h1 : binaryEnt α = binaryEntropy α := by
      unfold binaryEnt binaryEntropy negPLogP
      rw [if_neg (not_le.mpr hα0), if_neg (not_le.mpr (by linarith : 0 < 1 - α))]; ring
    rw [h1, hbh_α]
  set gap_h := 1 - binaryEnt α
  have hgap_eq : gap_h = 2 * ε := by dsimp [gap_h]; linarith
  have hgap_pos : 0 < gap_h := by linarith
  have hsqrtε_le_10 : Real.sqrt ε ≤ 1 / 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  set E_x := d_delta δ * (2 / 3 - Real.sqrt ε) * α - ε
  set E_tgt := min E_x (binaryKL (1 / 16) q)
  have hEtgt_comm : min (binaryKL (1 / 16) q) E_x = E_tgt := min_comm _ _
  rw [hEtgt_comm]
  set R₁ := log2 3 - ε
  set R₂ : ℝ := 3 / 2
  have hlog3_gt1 : (1 : ℝ) < log2 3 := by
    unfold log2; rw [one_lt_div (Real.log_pos one_lt_two)]
    exact Real.log_lt_log two_pos (by norm_num)
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < log2 (Fintype.card (Fin 3) : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]; dsimp [R₁]; linarith
  have hR₂_lt : R₂ < log2 (Fintype.card (Fin 2 × Fin 2) : ℝ) := by
    have h4 : (Fintype.card (Fin 2 × Fin 2) : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, log2_two_rpow]; dsimp [R₂]; norm_num
  refine le_of_forall_pos_le_add fun γ hγ => ?_
  have hlt_sum : R₁ + R₂ < log2 (Fintype.card (Fin 3) : ℝ) + log2 (Fintype.card (Fin 2 × Fin 2) : ℝ) := by
    linarith [hR₁_lt, hR₂_lt]
  have hge := slepianWolfErrorExponent_ge_of_eventually_le P hPpos hR₁_pos.le (by norm_num)
    hlt_sum (by norm_num : (0 : ℝ) < 2) (E := E_tgt - γ) ?_
  · linarith
  set ρ := min (γ / 2) (min (ε / 10) (1 / 2 - binaryEnt (1 / 16)))
  have hρ_pos : 0 < ρ := by
    refine lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have ht_lin : Filter.Tendsto (fun n : ℕ => (16 * ((n : ℝ) + 1)) * (2 : ℝ) ^ (-(n : ℝ) * ρ))
      Filter.atTop (nhds 0) := by
    have hhalf_pos : 0 < ρ / 2 := by linarith
    have he_pos : 0 < (ρ / 2) * Real.log 2 := mul_pos hhalf_pos (Real.log_pos one_lt_two)
    have hr2 : (2 : ℝ) ^ (-(ρ / 2)) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -(ρ / 2) < 0)
    have hpow2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr2).const_mul (16 * (1 + 1 / ((ρ / 2) * Real.log 2)))
    rw [mul_zero] at hpow2
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hpow2
    have hexp_ge : 1 + (n : ℝ) * ((ρ / 2) * Real.log 2) ≤ (2 : ℝ) ^ ((n : ℝ) * (ρ / 2)) := by
      rw [Real.rpow_def_of_pos two_pos]
      have := Real.add_one_le_exp (Real.log 2 * ((n : ℝ) * (ρ / 2)))
      linarith
    have hn1_le : ((n : ℝ) + 1) ≤ (1 + 1 / ((ρ / 2) * Real.log 2)) * (2 : ℝ) ^ ((n : ℝ) * (ρ / 2)) := by
      have h1 : (n : ℝ) ≤ (1 / ((ρ / 2) * Real.log 2)) * (2 : ℝ) ^ ((n : ℝ) * (ρ / 2)) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ he_pos]; linarith
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (ρ / 2)) := Real.one_le_rpow one_le_two (by positivity)
      linarith
    calc 16 * ((n : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℝ) * ρ)
        ≤ 16 * ((1 + 1 / ((ρ / 2) * Real.log 2)) * (2 : ℝ) ^ ((n : ℝ) * (ρ / 2))) * (2 : ℝ) ^ (-(n : ℝ) * ρ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1_le (by norm_num)) (by positivity)
      _ = 16 * (1 + 1 / ((ρ / 2) * Real.log 2)) * ((2 : ℝ) ^ (-(ρ / 2))) ^ n := by
          rw [mul_assoc (16 : ℝ), mul_assoc (1 + 1 / ((ρ / 2) * Real.log 2)), ← Real.rpow_add two_pos]
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; ring_nf
  have hev_lin := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_lin 1 zero_lt_one)).mono fun n hn => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn.le
  refine (hev_lin.and (Filter.eventually_ge_atTop 100)).mono ?_
  rintro n ⟨hlin, hn100⟩
  have hn_pos : 0 < n := by omega
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h16_le : 16 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * ρ) := by
    have hmul := mul_le_mul_of_nonneg_right hlin (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ρ))
    rw [mul_assoc, ← Real.rpow_add two_pos, show -(n : ℝ) * ρ + (n : ℝ) * ρ = 0 by ring,
      Real.rpow_zero, mul_one, one_mul] at hmul
    exact hmul
  set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  set M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  have h2R1_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.rpow_le_rpow_of_exponent_le one_le_two (by
          have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
          have : (1 / 2 : ℝ) ≤ R₁ := by dsimp [R₁]; linarith
          nlinarith)
  have hM1_ge : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ (M₁ : ℝ) := by
    have hfl : (2 : ℝ) ^ ((n : ℝ) * R₁) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hmax : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (M₁ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith
  let BallZ : Finset (Fin n → Fin 2) :=
    Finset.univ.filter fun z => ((Finset.univ.filter fun i => z i = 1).card : ℝ) ≤ (n : ℝ) * (1 / 16)
  have hBallZ_le : (BallZ.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEnt (1 / 16)) := by
    let e2B : (Fin n → Fin 2) ≃ (Fin n → Bool) :=
      Equiv.piCongrRight fun _ =>
        { toFun := fun b => decide (b = 1)
          invFun := fun b => if b then 1 else 0
          left_inv := fun b => by fin_cases b <;> rfl
          right_inv := fun b => by cases b <;> rfl }
    have hcard_eq : BallZ.card =
        (Finset.univ.filter fun u : Fin n → Bool => (hammingWtBool u : ℝ) ≤ (n : ℝ) * (1 / 16)).card := by
      refine Finset.card_bij (fun z _ => e2B z) (fun z hz => ?_) (fun _ _ _ _ h => e2B.injective h) (fun u hu => ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hwt : hammingWtBool (e2B z) = (Finset.univ.filter fun i => z i = 1).card :=
          congrArg Finset.card (by ext i; simp [e2B])
        rw [hwt]; exact (Finset.mem_filter.mp hz).2
      · refine ⟨e2B.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e2B.apply_symm_apply u⟩
        have hwt : (Finset.univ.filter fun i => (e2B.symm u) i = 1).card = hammingWtBool u :=
          congrArg Finset.card (by ext i; cases h : u i <;> simp [e2B, h])
        rw [hwt]; exact (Finset.mem_filter.mp hu).2
    rw [hcard_eq]
    exact card_hammingBall_le (by norm_num) (by norm_num)
  have hM2_ok : 2 ^ n * (BallZ.card + 1) ≤ M₂ := by
    have hle_real : ((2 ^ n * (BallZ.card + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) - 1 := by
      push_cast
      have hρ_le : ρ ≤ 1 / 2 - binaryEnt (1 / 16) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hB1 : (BallZ.card : ℝ) + 1 ≤ (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (1 / 2)) := by
        have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ρ) := by
          have : (16 : ℝ) ≤ 16 * ((n : ℝ) + 1) := by linarith
          linarith
        have hpow_le : (2 : ℝ) ^ ((n : ℝ) * binaryEnt (1 / 16)) * 16 ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / 2)) := by
          calc (2 : ℝ) ^ ((n : ℝ) * binaryEnt (1 / 16)) * 16
              ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEnt (1 / 16)) * (2 : ℝ) ^ ((n : ℝ) * ρ) :=
                mul_le_mul_of_nonneg_left h16 (by positivity)
            _ = (2 : ℝ) ^ ((n : ℝ) * (binaryEnt (1 / 16) + ρ)) := by
                rw [← Real.rpow_add two_pos]; congr 1; ring
            _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / 2)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEnt (1 / 16)) := by
          have hnn : 0 ≤ binaryEnt (1 / 16) := by
            unfold binaryEnt
            have h1 : log2 (1 / 16 : ℝ) ≤ 0 := by unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by norm_num) (by norm_num)) (Real.log_pos one_lt_two).le
            have h2 : log2 (1 - 1 / 16 : ℝ) ≤ 0 := by unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by norm_num) (by norm_num)) (Real.log_pos one_lt_two).le
            nlinarith
          exact Real.one_le_rpow one_le_two (by positivity)
        linarith
      have h2n_eq : (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) * (1 / 2)) = (2 : ℝ) ^ ((n : ℝ) * R₂) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; dsimp [R₂]; ring
      have h2R2_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := Real.rpow_le_rpow_of_exponent_le one_le_two (by
              have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
              dsimp [R₂]; nlinarith)
      calc (2 : ℝ) ^ n * ((BallZ.card : ℝ) + 1)
          ≤ (2 : ℝ) ^ n * ((1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (1 / 2))) := mul_le_mul_of_nonneg_left hB1 (by positivity)
        _ = (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * R₂) := by rw [← h2n_eq]; ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) - 1 := by linarith
    exact le_trans (Nat.le_floor (by linarith)) (le_max_right _ _)
  let eY : (Fin n → Fin 2) ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
  let eBZ : {z : Fin n → Fin 2 // z ∈ BallZ} ≃ Fin BallZ.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe BallZ)
  let f₂ : (Fin n → Fin 2 × Fin 2) → Fin M₂ := fun yz =>
    let y : Fin n → Fin 2 := fun i => (yz i).1
    let z : Fin n → Fin 2 := fun i => (yz i).2
    let zIdx : ℕ := if hz : z ∈ BallZ then (eBZ ⟨z, hz⟩).val else BallZ.card
    ⟨(eY y).val * (BallZ.card + 1) + zIdx, by
      have h1 := (eY y).isLt
      have h2 : zIdx < BallZ.card + 1 := by dsimp [zIdx]; split_ifs with hz; exact Nat.lt_succ_of_lt (eBZ ⟨z, hz⟩).isLt; exact Nat.lt_succ_self _
      have h3 : (eY y).val * (BallZ.card + 1) + zIdx < 2 ^ n * (BallZ.card + 1) := by
        calc (eY y).val * (BallZ.card + 1) + zIdx
            < (eY y).val * (BallZ.card + 1) + (BallZ.card + 1) := Nat.add_lt_add_left h2 _
          _ = ((eY y).val + 1) * (BallZ.card + 1) := by ring
          _ ≤ 2 ^ n * (BallZ.card + 1) := Nat.mul_le_mul_right _ h1
      omega⟩
  have hf₂_inj_on_ball : ∀ yz yz' : Fin n → Fin 2 × Fin 2,
      (fun i => (yz i).2) ∈ BallZ → f₂ yz' = f₂ yz → yz' = yz := by
    intro yz yz' hz heq
    have hval := congrArg Fin.val heq
    dsimp only [f₂] at hval
    set B1 := BallZ.card + 1
    have hB1 : 0 < B1 := Nat.succ_pos _
    set zIdx' := if hz' : (fun i => (yz' i).2) ∈ BallZ then (eBZ ⟨_, hz'⟩).val else BallZ.card
    set zIdx := (eBZ ⟨_, hz⟩).val
    have hlt' : zIdx' < B1 := by dsimp [zIdx', B1]; split_ifs with h'; exact Nat.lt_succ_of_lt (eBZ _).isLt; exact Nat.lt_succ_self _
    have hlt : zIdx < B1 := Nat.lt_succ_of_lt (eBZ _).isLt
    have hval' : (eY (fun i => (yz' i).1)).val * B1 + zIdx' = (eY (fun i => (yz i).1)).val * B1 + zIdx := by
      simpa [dif_pos hz, zIdx, zIdx', B1] using hval
    have hy_val : (eY (fun i => (yz' i).1)).val = (eY (fun i => (yz i).1)).val := by
      have hq1 := Nat.div_eq_of_lt hlt'
      have hq2 := Nat.div_eq_of_lt hlt
      have := congrArg (· / B1) hval'
      rw [mul_comm _ B1, Nat.mul_add_div hB1, mul_comm _ B1, Nat.mul_add_div hB1, hq1, hq2, add_zero, add_zero] at this
      exact this
    have hy_eq : (fun i => (yz' i).1) = (fun i => (yz i).1) := eY.injective (Fin.ext hy_val)
    have hz_val : zIdx' = zIdx := by rw [hy_val] at hval'; exact Nat.add_left_cancel hval'
    have hz'_mem : (fun i => (yz' i).2) ∈ BallZ := by
      by_contra hnot
      have : zIdx' = BallZ.card := dif_neg hnot
      have hlt2 : zIdx < BallZ.card := (eBZ _).isLt
      omega
    have hz_eq : (fun i => (yz' i).2) = (fun i => (yz i).2) := by
      have h1 : zIdx' = (eBZ ⟨_, hz'_mem⟩).val := dif_pos hz'_mem
      have h2 := eBZ.injective (Fin.ext (h1.symm.trans hz_val))
      exact congrArg Subtype.val h2
    funext i; exact Prod.ext (congrFun hy_eq i) (congrFun hz_eq i)
  let L_of : ℕ → ℕ := fun j =>
    Nat.floor (log2 ((M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ))))
  let s_of : ℕ → ℕ := fun j => min (n - j) (L_of j)
  let k_of : ℕ → ℕ := fun j => (n - j) - s_of j
  have hM1_ge_choose : ∀ j : ℕ, (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ)) ≤ (M₁ : ℝ) := by
    intro j
    have hch_le : (Nat.choose n j : ℝ) ≤ (2 : ℝ) ^ n := by
      have := Nat.choose_le_two_pow n j; exact_mod_cast this
    have hlog3_ge : (1.5 : ℝ) ≤ log2 3 := by
      have h89 : (2 : ℝ) ^ (3 : ℝ) < (3 : ℝ) ^ (2 : ℝ) := by norm_num
      have hlog : (3 : ℝ) < 2 * log2 3 := by
        have h1 := log2_lt_log2 (by positivity) h89
        rw [log2_two_rpow, log2_rpow (by norm_num)] at h1; linarith
      linarith
    have hR1_ge : (1.4 : ℝ) ≤ R₁ := by dsimp [R₁]; linarith
    have h2_ge : 2 * ((n : ℝ) + 1) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
      have hlin2 : 2 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * (0.4 : ℝ)) := by
        have hln2 : (0.5 : ℝ) < Real.log 2 := by
          rw [Real.lt_log_iff_exp_lt two_pos]
          have h1 : (0.5 : ℝ) < Real.exp (-0.5) := by
            linarith [Real.add_one_lt_exp (by norm_num : (-0.5 : ℝ) ≠ 0)]
          rw [Real.exp_neg, ← one_div] at h1
          have hpos : (0 : ℝ) < Real.exp 0.5 := Real.exp_pos _
          have := (lt_div_iff₀ hpos).mp h1; linarith
        have hn100r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        have hquad : 1 + (Real.log 2 * ((n : ℝ) * (0.4 : ℝ))) +
            (Real.log 2 * ((n : ℝ) * (0.4 : ℝ))) ^ 2 / 2 ≤
            Real.exp (Real.log 2 * ((n : ℝ) * (0.4 : ℝ))) := by
          have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.log 2 * ((n : ℝ) * (0.4 : ℝ))) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        rw [Real.rpow_def_of_pos two_pos]
        set x := Real.log 2 * ((n : ℝ) * (0.4 : ℝ))
        have hx_ge : (0.2 : ℝ) * (n : ℝ) ≤ x := by dsimp [x]; nlinarith
        nlinarith [sq_nonneg (x - 0.2 * (n : ℝ))]
      calc 2 * ((n : ℝ) + 1) * (2 : ℝ) ^ n
          ≤ (2 : ℝ) ^ ((n : ℝ) * (0.4 : ℝ)) * (2 : ℝ) ^ (n : ℝ) := by
            rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_right hlin2 (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * (1.4 : ℝ)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    calc (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ))
        ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ n := by push_cast; gcongr
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 := by linarith
      _ ≤ (M₁ : ℝ) := hM1_ge
  have hbudget1 : ∑ j ∈ Finset.range (n + 1), Nat.choose n j * 2 ^ (s_of j) ≤ M₁ := by
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((Nat.choose n j * 2 ^ (s_of j) : ℕ) : ℝ) ≤ (M₁ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      intro j hj
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch_pos : (0 : ℝ) < (Nat.choose n j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj_le)
      have hratio_ge1 : 1 ≤ (M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ)) :=
        (one_le_div (by positivity)).mpr (hM1_ge_choose j)
      have hlog_nn : 0 ≤ log2 ((M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ))) := by
        unfold log2; exact div_nonneg (Real.log_nonneg hratio_ge1) (Real.log_pos one_lt_two).le
      have h2s : (2 : ℝ) ^ (s_of j) ≤ (M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ)) := by
        calc (2 : ℝ) ^ (s_of j) ≤ (2 : ℝ) ^ (L_of j) := pow_le_pow_right₀ one_le_two (Nat.min_le_right _ _)
          _ = (2 : ℝ) ^ ((L_of j : ℝ)) := (Real.rpow_natCast 2 _).symm
          _ ≤ (2 : ℝ) ^ (log2 ((M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ)))) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hlog_nn)
          _ = (M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ)) := two_rpow_log2 (by positivity)
      push_cast
      calc (Nat.choose n j : ℝ) * (2 : ℝ) ^ (s_of j)
          ≤ (Nat.choose n j : ℝ) * ((M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ))) :=
            mul_le_mul_of_nonneg_left h2s hch_pos.le
        _ = (M₁ : ℝ) / ((n : ℝ) + 1) := by push_cast; field_simp [hch_pos.ne']
    have hsum_real : ((∑ j ∈ Finset.range (n + 1), Nat.choose n j * 2 ^ (s_of j) : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
      rw [Nat.cast_sum]
      calc _ ≤ ∑ _j ∈ Finset.range (n + 1), (M₁ : ℝ) / ((n + 1 : ℕ) : ℝ) := Finset.sum_le_sum hterm
        _ = ((n + 1 : ℕ) : ℝ) * ((M₁ : ℝ) / ((n + 1 : ℕ) : ℝ)) := by simp
        _ = (M₁ : ℝ) := mul_div_cancel₀ _ (by positivity)
    exact_mod_cast hsum_real
  have hkj_props : ∀ j ≤ n, 0 < k_of j →
      (n : ℝ) * (2 / 3 - Real.sqrt ε) ≤ ((n - j : ℕ) : ℝ) ∧
      (2 : ℝ) ^ (k_of j) ≤ 4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * ε) ∧
      ∃ H : Fin (s_of j) → Fin (n - j) → ZMod 2,
        ((Finset.univ.filter fun c : Fin (n - j) → ZMod 2 => c ≠ 0 ∧ ∀ r, ∑ i, H r i * c i = 0).card : ℝ) ≤
          2 * (2 : ℝ) ^ (k_of j) ∧
        ∀ c : Fin (n - j) → ZMod 2, c ≠ 0 → (∀ r, ∑ i, H r i * c i = 0) →
          ((n - j : ℕ) : ℝ) * α ≤ ((Finset.univ.filter fun i => c i = 1).card : ℝ) := by
    intro j hj hkj_pos
    have hs_eq : s_of j = L_of j := by
      dsimp only [k_of, s_of] at hkj_pos ⊢
      exact min_eq_right (by omega)
    have hch_pos : (0 : ℝ) < (Nat.choose n j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
    have h2L_ge : (M₁ : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ)) ≤ (2 : ℝ) ^ (L_of j) := by
      have hratio_pos : 0 < (M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ)) := by positivity
      have hlt := Nat.sub_one_lt_floor (log2 ((M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ))))
      calc (M₁ : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ))
          = (2 : ℝ) ^ (log2 ((M₁ : ℝ) / (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ))) - 1) := by
            rw [Real.rpow_sub two_pos, Real.rpow_one, two_rpow_log2 hratio_pos]; ring
        _ ≤ (2 : ℝ) ^ ((L_of j : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hlt.le
        _ = (2 : ℝ) ^ (L_of j) := Real.rpow_natCast 2 _
    have h2k_quad : (2 : ℝ) ^ (k_of j) ≤
        4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (ε - 2 * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2)) := by
      have h2k_eq : (2 : ℝ) ^ (k_of j) = (2 : ℝ) ^ (n - j) / (2 : ℝ) ^ (L_of j) := by
        rw [← hs_eq]; dsimp only [k_of]
        have hs_le : s_of j ≤ n - j := Nat.min_le_left _ _
        rw [eq_div_iff (by positivity : (2 : ℝ) ^ (s_of j) ≠ 0), ← pow_add, Nat.sub_add_cancel hs_le]
      rw [h2k_eq]
      have h3n : (3 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 3) := by
        conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 (by norm_num : (0 : ℝ) < 3), ← Real.rpow_mul two_pos.le, mul_comm]
      calc (2 : ℝ) ^ (n - j) / (2 : ℝ) ^ (L_of j)
          ≤ (2 : ℝ) ^ (n - j) / ((M₁ : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2L_ge
        _ = 2 * ((n + 1 : ℕ) : ℝ) * ((Nat.choose n j : ℝ) * (2 : ℝ) ^ (n - j)) / (M₁ : ℝ) := by
            field_simp [hch_pos.ne', (by positivity : (0 : ℝ) < (M₁ : ℝ)).ne']
        _ ≤ 2 * ((n + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ n * (2 : ℝ) ^ (-2 * (n : ℝ) * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2)) /
              ((2 : ℝ) ^ ((n : ℝ) * R₁) / 2) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hM1_ge
            exact mul_le_mul_of_nonneg_left (choose_mul_two_pow_le hn_pos hj) (by positivity)
        _ = 4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (ε - 2 * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2)) := by
            rw [h3n]; push_cast
            have hpow : (2 : ℝ) ^ ((n : ℝ) * log2 3) * (2 : ℝ) ^ (-2 * (n : ℝ) * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2) /
                (2 : ℝ) ^ ((n : ℝ) * R₁) =
                (2 : ℝ) ^ ((n : ℝ) * (ε - 2 * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2)) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]; congr 1; dsimp [R₁]; ring
            calc 2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ ((n : ℝ) * log2 3) * (2 : ℝ) ^ (-2 * (n : ℝ) * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2)) /
                  ((2 : ℝ) ^ ((n : ℝ) * R₁) / 2)
                = 4 * ((n : ℝ) + 1) * (((2 : ℝ) ^ ((n : ℝ) * log2 3) * (2 : ℝ) ^ (-2 * (n : ℝ) * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2)) /
                  (2 : ℝ) ^ ((n : ℝ) * R₁)) := by ring
              _ = _ := by rw [hpow]
    have hm_ge : (n : ℝ) * (2 / 3 - Real.sqrt ε) ≤ ((n - j : ℕ) : ℝ) := by
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (k_of j) := by exact_mod_cast Nat.one_le_two_pow
      have h4_le : 4 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * ρ) := by linarith
      have hcomb : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (ρ + ε - 2 * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2)) := by
        calc (1 : ℝ) ≤ (2 : ℝ) ^ (k_of j) := h1_le
          _ ≤ 4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (ε - 2 * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2)) := h2k_quad
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * ρ) * (2 : ℝ) ^ ((n : ℝ) * (ε - 2 * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2)) :=
              mul_le_mul_of_nonneg_right h4_le (by positivity)
          _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring
      have hexp_nn : 0 ≤ (n : ℝ) * (ρ + ε - 2 * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2) := by
        conv_lhs at hcomb => rw [← Real.rpow_zero (2 : ℝ)]
        exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hcomb
      have hρ_le_ε : ρ ≤ ε / 2 := by
        have : ρ ≤ ε / 10 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have hsq_le : ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2 ≤ ε := by nlinarith
      have habs_le : |(j : ℝ) / (n : ℝ) - 1 / 3| ≤ Real.sqrt ε := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
      have hj_le_r : (j : ℝ) / (n : ℝ) ≤ 1 / 3 + Real.sqrt ε := by linarith [(abs_le.mp habs_le).2]
      have hj_le_n : (j : ℝ) ≤ (n : ℝ) * (1 / 3 + Real.sqrt ε) := by linarith [(div_le_iff₀ hn_pos_real).mp hj_le_r]
      rw [Nat.cast_sub hj]; linarith
    have h2k_le : (2 : ℝ) ^ (k_of j) ≤ 4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * ε) := by
      refine le_trans h2k_quad (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity))
      have hsq : 0 ≤ 2 * ((j : ℝ) / (n : ℝ) - 1 / 3) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hn_pos_real.le
    refine ⟨hm_ge, h2k_le, ?_⟩
    set m := n - j
    set Δ := Nat.ceil ((m : ℝ) * α)
    have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
      have : 2 / 3 - Real.sqrt ε ≥ 1 / 2 := by linarith
      nlinarith
    have hball_ok : ((Finset.univ.filter fun c : Fin m → ZMod 2 =>
        c ≠ 0 ∧ (Finset.univ.filter fun i => c i = 1).card < Δ).card : ℝ) ≤ (2 : ℝ) ^ (s_of j) / 4 := by
      let e2B : (Fin m → ZMod 2) ≃ (Fin m → Bool) :=
        Equiv.piCongrRight fun _ =>
          { toFun := fun b => decide (b = 1)
            invFun := fun b => if b then 1 else 0
            left_inv := fun b => by fin_cases b <;> rfl
            right_inv := fun b => by cases b <;> rfl }
      have hcard_le : (Finset.univ.filter fun c : Fin m → ZMod 2 =>
          c ≠ 0 ∧ (Finset.univ.filter fun i => c i = 1).card < Δ).card ≤
          (Finset.univ.filter fun u : Fin m → Bool => (hammingWtBool u : ℝ) ≤ (m : ℝ) * α).card := by
        refine Finset.card_le_card_of_injOn e2B (fun c hc => ?_) (fun _ _ _ _ h => e2B.injective h)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt : (Finset.univ.filter fun i => c i = 1).card < Δ := (Finset.mem_filter.mp hc).2.2
        have hle_mα : ((Finset.univ.filter fun i => c i = 1).card : ℝ) ≤ (m : ℝ) * α := by
          have : ¬ ((m : ℝ) * α < ((Finset.univ.filter fun i => c i = 1).card : ℝ)) := by
            intro hgt; have := Nat.ceil_le.mpr hgt.le; omega
          linarith
        have hwt : hammingWtBool (e2B c) = (Finset.univ.filter fun i => c i = 1).card :=
          congrArg Finset.card (by ext i; simp [e2B])
        rwa [hwt]
      have hball_vol : ((Finset.univ.filter fun c : Fin m → ZMod 2 =>
          c ≠ 0 ∧ (Finset.univ.filter fun i => c i = 1).card < Δ).card : ℝ) ≤
          (2 : ℝ) ^ ((m : ℝ) * binaryEnt α) :=
        le_trans (Nat.cast_le.mpr hcard_le) (card_hammingBall_le hα0 hα_lt_half.le)
      have h4_2k : 4 * (2 : ℝ) ^ (k_of j) ≤ (2 : ℝ) ^ ((m : ℝ) * gap_h) := by
        have hρ_le_10 : ρ ≤ ε / 10 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hm_ge_17 : (17 / 30 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
          have : (17 / 30 : ℝ) ≤ 2 / 3 - Real.sqrt ε := by linarith
          nlinarith
        calc 4 * (2 : ℝ) ^ (k_of j)
            ≤ 4 * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * ε)) := mul_le_mul_of_nonneg_left h2k_le (by norm_num)
          _ = (16 * ((n : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) * ε) := by ring
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * ρ) * (2 : ℝ) ^ ((n : ℝ) * ε) := mul_le_mul_of_nonneg_right h16_le (by positivity)
          _ = (2 : ℝ) ^ ((n : ℝ) * (ρ + ε)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
          _ ≤ (2 : ℝ) ^ ((m : ℝ) * gap_h) := Real.rpow_le_rpow_of_exponent_le one_le_two (by
                rw [hgap_eq]; nlinarith)
      have h2m_eq : (2 : ℝ) ^ ((m : ℝ) * binaryEnt α) * (2 : ℝ) ^ ((m : ℝ) * gap_h) = (2 : ℝ) ^ m := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_natCast]; congr 1; dsimp [gap_h]; ring
      have h2m_sk : (2 : ℝ) ^ m = (2 : ℝ) ^ (s_of j) * (2 : ℝ) ^ (k_of j) := by
        dsimp only [k_of, m]; rw [← pow_add, Nat.add_sub_cancel' (Nat.min_le_left _ _)]
      have hprod : (2 : ℝ) ^ ((m : ℝ) * binaryEnt α) * (4 * (2 : ℝ) ^ (k_of j)) ≤
          (2 : ℝ) ^ (s_of j) * (2 : ℝ) ^ (k_of j) := by
        rw [← h2m_sk, ← h2m_eq]
        exact mul_le_mul_of_nonneg_left h4_2k (by positivity)
      have hle4 : (2 : ℝ) ^ ((m : ℝ) * binaryEnt α) * 4 ≤ (2 : ℝ) ^ (s_of j) :=
        le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k_of j))
      linarith
    obtain ⟨H, hker_card, hker_wt⟩ := exists_good_parity_check (Nat.min_le_left _ _) hball_ok
    refine ⟨H, hker_card, fun c hc hker => ?_⟩
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (hker_wt c hc hker))
  let H_of : ∀ j : ℕ, Fin (s_of j) → Fin (n - j) → ZMod 2 := fun j =>
    if h : j ≤ n ∧ 0 < k_of j then Classical.choose (hkj_props j h.1 h.2).2.2
    else fun r i => if r.val = i.val then 1 else 0
  let uOf : (Fin n → Fin 3) → (Fin n → Bool) := fun x i => decide (x i = 1)
  let nonOneFin : ∀ u : Fin n → Bool, {i : Fin n // u i = false} ≃ Fin (n - hammingWtBool u) := fun u =>
    Fintype.equivFinOfCardEq (by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => u i = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      have hcard : Fintype.card {i : Fin n // u i = false} =
          (Finset.univ.filter fun i : Fin n => ¬ u i = true).card := by
        rw [Fintype.card_subtype]
        exact congrArg Finset.card (by ext i; cases u i <;> simp)
      unfold hammingWtBool; omega)
  let bOf : ∀ x : Fin n → Fin 3, Fin (n - hammingWtBool (uOf x)) → ZMod 2 := fun x r =>
    if x ((nonOneFin (uOf x)).symm r).val = 2 then 1 else 0
  let synOf : ∀ x : Fin n → Fin 3, Fin (s_of (hammingWtBool (uOf x))) → ZMod 2 := fun x r =>
    ∑ i : Fin (n - hammingWtBool (uOf x)), H_of (hammingWtBool (uOf x)) r i * bOf x i
  let wtSet : ℕ → Finset (Fin n → Bool) := fun j => Finset.univ.filter fun u => hammingWtBool u = j
  have hwtSet_card : ∀ j, (wtSet j).card = Nat.choose n j := fun j => by
    have hpc : ((Finset.univ : Finset (Fin n)).powersetCard j).card = Nat.choose n j := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hpc]
    refine Finset.card_bij (fun u _ => Finset.univ.filter fun i => u i = true)
      (fun u hu => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun u₁ _ u₂ _ heq => by
        funext i; have := Finset.ext_iff.mp heq i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all)
      (fun S hS => ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        unfold hammingWtBool
        have : Finset.univ.filter (fun i : Fin n => decide (i ∈ S) = true) = S := by ext i; simp
        rw [this]; exact (Finset.mem_powersetCard.mp hS).2⟩, by ext i; simp⟩)
  let eWt : ∀ j, {u : Fin n → Bool // u ∈ wtSet j} ≃ Fin (Nat.choose n j) := fun j =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hwtSet_card j])
  let eSyn : ∀ j, (Fin (s_of j) → ZMod 2) ≃ Fin (2 ^ (s_of j)) := fun j =>
    Fintype.equivFinOfCardEq (by simp [ZMod.card])
  let offset : ℕ → ℕ := fun j => ∑ l ∈ Finset.range j, Nat.choose n l * 2 ^ (s_of l)
  let f₁ : (Fin n → Fin 3) → Fin M₁ := fun x =>
    let j := hammingWtBool (uOf x)
    have hj : j ≤ n := by unfold j hammingWtBool; exact le_trans (Finset.card_filter_le _ _) (by simp)
    ⟨offset j + (eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j) +
      (eSyn j (synOf x)).val, by
      have h1 := (eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).isLt
      have h2 := (eSyn j (synOf x)).isLt
      have hlt_block : (eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j) + (eSyn j (synOf x)).val <
          Nat.choose n j * 2 ^ (s_of j) := by
        calc _ < (eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j) + 2 ^ (s_of j) := Nat.add_lt_add_left h2 _
          _ = ((eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val + 1) * 2 ^ (s_of j) := by ring
          _ ≤ Nat.choose n j * 2 ^ (s_of j) := Nat.mul_le_mul_right _ h1
      have hsum_le : offset j + Nat.choose n j * 2 ^ (s_of j) ≤
          ∑ l ∈ Finset.range (n + 1), Nat.choose n l * 2 ^ (s_of l) := by
        rw [← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hj))
      have hlt_tot : offset j + ((eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j) +
          (eSyn j (synOf x)).val) < M₁ :=
        lt_of_lt_of_le (Nat.add_lt_add_left hlt_block _) (le_trans hsum_le hbudget1)
      omega⟩
  have hf₁_eq_imp : ∀ x x' : Fin n → Fin 3, f₁ x' = f₁ x →
      uOf x' = uOf x ∧ ∀ r : Fin (s_of (hammingWtBool (uOf x))),
        ∑ i : Fin (n - hammingWtBool (uOf x)), H_of (hammingWtBool (uOf x)) r i *
          ((if x' ((nonOneFin (uOf x)).symm i).val = 2 then (1 : ZMod 2) else 0) - bOf x i) = 0 := by
    intro x x' hfx
    set j := hammingWtBool (uOf x); set j' := hammingWtBool (uOf x')
    have hval : offset j' + (eWt j' ⟨uOf x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j') +
        (eSyn j' (synOf x')).val =
        offset j + (eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j) +
        (eSyn j (synOf x)).val := congrArg Fin.val hfx
    have hlt_j : ∀ a : Fin n → Fin 3,
        (eWt (hammingWtBool (uOf a)) ⟨uOf a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val *
          2 ^ (s_of (hammingWtBool (uOf a))) + (eSyn _ (synOf a)).val <
        Nat.choose n (hammingWtBool (uOf a)) * 2 ^ (s_of (hammingWtBool (uOf a))) := fun a => by
      have h1 := (eWt (hammingWtBool (uOf a)) ⟨uOf a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).isLt
      have h2 := (eSyn _ (synOf a)).isLt
      calc _ < _ + 2 ^ (s_of (hammingWtBool (uOf a))) := Nat.add_lt_add_left h2 _
        _ = ((eWt (hammingWtBool (uOf a)) ⟨uOf a, _⟩).val + 1) * 2 ^ (s_of (hammingWtBool (uOf a))) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h1
    have hj_eq : j' = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : offset j' + Nat.choose n j' * 2 ^ (s_of j') ≤ offset j := by
          dsimp only [offset]; rw [← Finset.sum_range_succ]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
        have h2 : (eWt j' ⟨uOf x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j') +
            (eSyn j' (synOf x')).val < Nat.choose n j' * 2 ^ (s_of j') := hlt_j x'
        omega
      · have h1 : offset j + Nat.choose n j * 2 ^ (s_of j) ≤ offset j' := by
          dsimp only [offset]; rw [← Finset.sum_range_succ]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono hgt)
        have h2 : (eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j) +
            (eSyn j (synOf x)).val < Nat.choose n j * 2 ^ (s_of j) := hlt_j x
        omega
    have hblock : (eWt j' ⟨uOf x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j) +
        (eSyn j' (synOf x')).val =
        (eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j) +
        (eSyn j (synOf x)).val := by
      have hoff : offset j' = offset j := congrArg offset hj_eq
      have hs : 2 ^ (s_of j') = 2 ^ (s_of j) := congrArg (fun k => 2 ^ (s_of k)) hj_eq
      have h1 : offset j' + (eWt j' ⟨uOf x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j') =
          offset j + (eWt j' ⟨uOf x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val * 2 ^ (s_of j) := by
        rw [hoff, hs]
      omega
    have h2pos : 0 < 2 ^ (s_of j) := by positivity
    have hq1 : (eSyn j' (synOf x')).val / 2 ^ (s_of j) = 0 :=
      Nat.div_eq_of_lt (by rw [← hj_eq]; exact (eSyn j' (synOf x')).isLt)
    have hq2 := Nat.div_eq_of_lt (eSyn j (synOf x)).isLt
    have hu_val : (eWt j' ⟨uOf x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val =
        (eWt j ⟨uOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val := by
      have := congrArg (· / 2 ^ (s_of j)) hblock
      rw [mul_comm _ (2 ^ (s_of j)), Nat.mul_add_div h2pos, mul_comm _ (2 ^ (s_of j)), Nat.mul_add_div h2pos,
        hq1, hq2, add_zero, add_zero] at this
      exact this
    have hwt_inj : ∀ {j₁ j₂ : ℕ} (h : j₁ = j₂) (u₁ : {u // u ∈ wtSet j₁}) (u₂ : {u // u ∈ wtSet j₂}),
        (eWt j₁ u₁).val = (eWt j₂ u₂).val → u₁.val = u₂.val := by
      rintro j₁ _ rfl u₁ u₂ h; exact congrArg Subtype.val ((eWt j₁).injective (Fin.ext h))
    have hu_eq : uOf x' = uOf x := hwt_inj hj_eq _ _ hu_val
    refine ⟨hu_eq, fun r => ?_⟩
    have hsyn_val : (eSyn j' (synOf x')).val = (eSyn j (synOf x)).val := by
      rw [hu_val] at hblock; exact Nat.add_left_cancel hblock
    have hsyn_inj : ∀ {j₁ j₂ : ℕ} (h : j₁ = j₂) (s₁ : Fin (s_of j₁) → ZMod 2) (s₂ : Fin (s_of j₂) → ZMod 2),
        (eSyn j₁ s₁).val = (eSyn j₂ s₂).val → ∀ r : Fin (s_of j₂), s₁ ⟨r.val, h.symm ▸ r.isLt⟩ = s₂ r := by
      rintro j₁ _ rfl s₁ s₂ h r; exact congrFun ((eSyn j₁).injective (Fin.ext h)) r
    have hsyn_eq_r := hsyn_inj hj_eq (synOf x') (synOf x) hsyn_val r
    have htrans : ∀ (u₁ u₂ : Fin n → Bool) (hu : u₁ = u₂) (h : hammingWtBool u₁ = hammingWtBool u₂)
        (r : Fin (s_of (hammingWtBool u₂))),
        (∑ i : Fin (n - hammingWtBool u₁), H_of (hammingWtBool u₁) ⟨r.val, h.symm ▸ r.isLt⟩ i *
          (if x' ((nonOneFin u₁).symm i).val = 2 then (1 : ZMod 2) else 0)) =
        (∑ i : Fin (n - hammingWtBool u₂), H_of (hammingWtBool u₂) r i *
          (if x' ((nonOneFin u₂).symm i).val = 2 then (1 : ZMod 2) else 0)) := by
      rintro u₁ _ rfl _ r; rfl
    have hsyn_r : (∑ i : Fin (n - j), H_of j r i * (if x' ((nonOneFin (uOf x)).symm i).val = 2 then (1 : ZMod 2) else 0)) =
        synOf x r := by
      rw [← htrans (uOf x') (uOf x) hu_eq hj_eq r]; exact hsyn_eq_r
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    change (∑ i : Fin (n - j), H_of j r i * (if x' ((nonOneFin (uOf x)).symm i).val = 2 then (1 : ZMod 2) else 0)) - synOf x r = 0
    rw [hsyn_r, sub_self]
  have hle_min : swMinError P n M₁ M₂ ≤ swCodeError P n M₁ M₂ f₁ f₂ (swMapDecoder P f₁ f₂) := by
    unfold swMinError
    refine csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl⟩
      ⟨f₁, f₂, swMapDecoder P f₁ f₂, rfl⟩
  refine le_trans hle_min ?_
  change (∑ x : Fin n → Fin 3, ∑ yz : Fin n → Fin 2 × Fin 2,
      if swMapDecoder P f₁ f₂ (f₁ x, f₂ yz) ≠ (x, yz) then prodProb P x yz else 0) ≤ _
  have hsplit_yz : (∑ x : Fin n → Fin 3, ∑ yz : Fin n → Fin 2 × Fin 2,
      if swMapDecoder P f₁ f₂ (f₁ x, f₂ yz) ≠ (x, yz) then prodProb P x yz else 0) ≤
      (∑ yz ∈ Finset.univ.filter (fun yz : Fin n → Fin 2 × Fin 2 => (fun i => (yz i).2) ∉ BallZ),
        ∑ x : Fin n → Fin 3, prodProb P x yz) +
      (∑ x : Fin n → Fin 3, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
        ∏ i : Fin n, bhattKernelX P (x i) (x' i)) := by
    have hpt : ∀ (x : Fin n → Fin 3) (yz : Fin n → Fin 2 × Fin 2),
        (if swMapDecoder P f₁ f₂ (f₁ x, f₂ yz) ≠ (x, yz) then prodProb P x yz else 0) ≤
        (if (fun i => (yz i).2) ∉ BallZ then prodProb P x yz else 0) +
        (if (fun i => (yz i).2) ∈ BallZ then
          ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
            Real.sqrt (prodProb P x yz * prodProb P x' yz) else 0) := by
      intro x yz
      by_cases hz : (fun i => (yz i).2) ∈ BallZ
      · rw [if_neg (not_not.mpr hz), zero_add, if_pos hz]
        by_cases herr : swMapDecoder P f₁ f₂ (f₁ x, f₂ yz) ≠ (x, yz)
        · rw [if_pos herr]
          let rect := Finset.univ.filter (fun p : (Fin n → Fin 3) × (Fin n → Fin 2 × Fin 2) =>
            f₁ p.1 = f₁ x ∧ f₂ p.2 = f₂ yz)
          have hne : rect.Nonempty := ⟨(x, yz), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
          set p' := swMapDecoder P f₁ f₂ (f₁ x, f₂ yz)
          have hdef : p' = Classical.choose (Finset.exists_max_image rect (fun p => prodProb P p.1 p.2) hne) := by
            dsimp only [p', swMapDecoder]; rw [dif_pos hne]
          have hspec := Classical.choose_spec (Finset.exists_max_image rect (fun p => prodProb P p.1 p.2) hne)
          rw [← hdef] at hspec
          have hp2 : p'.2 = yz := hf₂_inj_on_ball yz p'.2 hz (Finset.mem_filter.mp hspec.1).2.2
          have hp1_ne : p'.1 ≠ x := fun h => herr (Prod.ext h hp2)
          have hle_p : prodProb P x yz ≤ prodProb P p'.1 yz := by
            have h1 : prodProb P x yz ≤ prodProb P p'.1 p'.2 :=
              hspec.2 (x, yz) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)
            rwa [hp2] at h1
          have hsqrt : prodProb P x yz ≤ Real.sqrt (prodProb P x yz * prodProb P p'.1 yz) := by
            calc prodProb P x yz = Real.sqrt (prodProb P x yz * prodProb P x yz) :=
                  (Real.sqrt_mul_self (prodProb_nonneg P x yz)).symm
              _ ≤ Real.sqrt (prodProb P x yz * prodProb P p'.1 yz) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle_p (prodProb_nonneg P x yz))
          exact le_trans hsqrt (Finset.single_le_sum (fun _ _ => Real.sqrt_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_ne, (Finset.mem_filter.mp hspec.1).2.1⟩))
        · rw [if_neg herr]; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      · rw [if_pos hz, if_neg hz, add_zero]
        split_ifs
        · exact le_rfl
        · exact prodProb_nonneg P x yz
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun yz (_ : yz ∈ Finset.univ) => hpt x yz
    simp_rw [Finset.sum_add_distrib] at hsum
    have hT1 : (∑ x : Fin n → Fin 3, ∑ yz : Fin n → Fin 2 × Fin 2,
        if (fun i => (yz i).2) ∉ BallZ then prodProb P x yz else 0) =
        ∑ yz ∈ Finset.univ.filter (fun yz : Fin n → Fin 2 × Fin 2 => (fun i => (yz i).2) ∉ BallZ),
          ∑ x : Fin n → Fin 3, prodProb P x yz := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun yz _ => ?_
      by_cases h : (fun i => (yz i).2) ∉ BallZ <;> simp [h]
    have hT2 : (∑ x : Fin n → Fin 3, ∑ yz : Fin n → Fin 2 × Fin 2,
        if (fun i => (yz i).2) ∈ BallZ then
          ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
            Real.sqrt (prodProb P x yz * prodProb P x' yz) else 0) ≤
        ∑ x : Fin n → Fin 3, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
          ∏ i : Fin n, bhattKernelX P (x i) (x' i) := by
      refine Finset.sum_le_sum fun x _ => ?_
      calc (∑ yz : Fin n → Fin 2 × Fin 2, if (fun i => (yz i).2) ∈ BallZ then
              ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
                Real.sqrt (prodProb P x yz * prodProb P x' yz) else 0)
          ≤ ∑ yz : Fin n → Fin 2 × Fin 2,
              ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
                Real.sqrt (prodProb P x yz * prodProb P x' yz) :=
            Finset.sum_le_sum fun yz _ => by
              split_ifs; exact le_rfl; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        _ = ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
              ∑ yz : Fin n → Fin 2 × Fin 2, Real.sqrt (prodProb P x yz * prodProb P x' yz) := Finset.sum_comm
        _ = ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
              ∏ i : Fin n, bhattKernelX P (x i) (x' i) := by
            refine Finset.sum_congr rfl fun x' _ => ?_
            have hfac : ∀ yz : Fin n → Fin 2 × Fin 2,
                Real.sqrt (prodProb P x yz * prodProb P x' yz) =
                  ∏ i : Fin n, Real.sqrt (P.pmf (x i, yz i) * P.pmf (x' i, yz i)) := fun yz => by
              unfold prodProb; rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (P.nonneg _) (P.nonneg _))]
            simp_rw [hfac]
            exact (Fintype.prod_sum (fun i yzi => Real.sqrt (P.pmf (x i, yzi) * P.pmf (x' i, yzi)))).symm
    linarith
  have hTerm1_le : (∑ yz ∈ Finset.univ.filter (fun yz : Fin n → Fin 2 × Fin 2 => (fun i => (yz i).2) ∉ BallZ),
      ∑ x : Fin n → Fin 3, prodProb P x yz) ≤ (2 : ℝ) ^ (-(n : ℝ) * binaryKL (1 / 16) q) := by
    let eYZ : (Fin n → Fin 2 × Fin 2) ≃ (Fin n → Fin 2) × (Fin n → Fin 2) :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hre : (∑ yz ∈ Finset.univ.filter (fun yz : Fin n → Fin 2 × Fin 2 => (fun i => (yz i).2) ∉ BallZ),
        ∑ x : Fin n → Fin 3, prodProb P x yz) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Fin 2 => z ∉ BallZ),
          ∏ i : Fin n, (if z i = 1 then q else 1 - q) := by
      have hmarg : ∀ z : Fin n → Fin 2,
          (∑ y : Fin n → Fin 2, ∑ x : Fin n → Fin 3, prodProb P x (fun i => (y i, z i))) =
            ∏ i : Fin n, (if z i = 1 then q else 1 - q) := fun z => by
        rw [Finset.sum_comm]
        have hinner' : ∀ x : Fin n → Fin 3,
            (∑ y : Fin n → Fin 2, prodProb P x (fun i => (y i, z i))) =
              ∏ i : Fin n, ((1 / 3 : ℝ) * (if z i = 1 then q else 1 - q)) := fun x => by
          unfold prodProb
          rw [(Fintype.prod_sum (fun i yi => P.pmf (x i, (yi, z i)))).symm]
          refine Finset.prod_congr rfl fun i _ => ?_
          change ∑ y : Fin 2, (1 / 3 : ℝ) * (W_delta δ hδ0 hδ1).trans (x i) y * (if z i = 1 then q else 1 - q) = _
          rw [← Finset.sum_mul, ← Finset.mul_sum, (W_delta δ hδ0 hδ1).sum_one (x i), mul_one]
        simp_rw [hinner', Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        push_cast; rw [← mul_assoc, ← mul_pow]; norm_num
      rw [Finset.sum_filter]
      rw [Fintype.sum_equiv eYZ
        (fun a : Fin n → Fin 2 × Fin 2 => if (fun i => (a i).2) ∉ BallZ then ∑ x : Fin n → Fin 3, prodProb P x a else 0)
        (fun p : (Fin n → Fin 2) × (Fin n → Fin 2) =>
          if p.2 ∉ BallZ then ∑ x : Fin n → Fin 3, prodProb P x (fun i => (p.1 i, p.2 i)) else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hnot : z ∉ BallZ
      · simp_rw [if_pos hnot, hmarg z]
      · simp [hnot]
    rw [hre]
    let e2B : (Fin n → Fin 2) ≃ (Fin n → Bool) :=
      Equiv.piCongrRight fun _ =>
        { toFun := fun b => decide (b = 1)
          invFun := fun b => if b then 1 else 0
          left_inv := fun b => by fin_cases b <;> rfl
          right_inv := fun b => by cases b <;> rfl }
    have hsum_eq : (∑ z ∈ Finset.univ.filter (fun z : Fin n → Fin 2 => z ∉ BallZ),
        ∏ i : Fin n, (if z i = 1 then q else 1 - q)) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => (n : ℝ) * (1 / 16) < (hammingWtBool u : ℝ)),
          q ^ (hammingWtBool u) * (1 - q) ^ (n - hammingWtBool u) := by
      refine Finset.sum_bij (fun z _ => e2B z) (fun z hz => ?_) (fun _ _ _ _ h => e2B.injective h)
        (fun u hu => ?_) (fun z _ => ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hnot : z ∉ BallZ := (Finset.mem_filter.mp hz).2
        have hgt : (n : ℝ) * (1 / 16) < ((Finset.univ.filter fun i => z i = 1).card : ℝ) := by
          by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hwt : hammingWtBool (e2B z) = (Finset.univ.filter fun i => z i = 1).card :=
          congrArg Finset.card (by ext i; simp [e2B])
        rwa [hwt]
      · refine ⟨e2B.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e2B.apply_symm_apply u⟩
        have hgt : (n : ℝ) * (1 / 16) < (hammingWtBool u : ℝ) := (Finset.mem_filter.mp hu).2
        have hwt : (Finset.univ.filter fun i => (e2B.symm u) i = 1).card = hammingWtBool u :=
          congrArg Finset.card (by ext i; cases h : u i <;> simp [e2B, h])
        intro hmem; have hle := (Finset.mem_filter.mp hmem).2; rw [hwt] at hle; linarith
      · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hwt : (Finset.univ.filter fun i => z i = 1).card = hammingWtBool (e2B z) :=
          congrArg Finset.card (by ext i; simp [e2B])
        have hcompl : (Finset.univ.filter fun i : Fin n => ¬ z i = 1).card = n - hammingWtBool (e2B z) := by
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (p := fun i => z i = 1)
          simp only [Finset.card_univ, Fintype.card_fin] at hsum; omega
        rw [hwt, hcompl]
    rw [hsum_eq]
    exact chernoff_bernoulli_upper hq0 hq1 (by norm_num)
  have hTerm2_le : (∑ x : Fin n → Fin 3, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
      ∏ i : Fin n, bhattKernelX P (x i) (x' i)) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E_x - γ)) := by
    have hKX_self : ∀ a : Fin 3, bhattKernelX P a a = 1 / 3 := fun a => by
      unfold bhattKernelX
      have h1 : ∀ yz : Fin 2 × Fin 2, Real.sqrt (P.pmf (a, yz) * P.pmf (a, yz)) = P.pmf (a, yz) :=
        fun yz => Real.sqrt_mul_self (P.nonneg _)
      simp_rw [h1]
      rw [Fintype.sum_prod_type]
      have hz : ∀ y : Fin 2, ∑ z : Fin 2, P.pmf (a, (y, z)) = (1 / 3 : ℝ) * W.trans a y := fun y => by
        simp [P, P_3x4, Fin.sum_univ_two, W]; ring
      simp_rw [hz, ← Finset.mul_sum, W.sum_one a, mul_one]
    have hKX_02 : bhattKernelX P 0 2 = (1 / 3 : ℝ) * (2 : ℝ) ^ (-d_delta δ) ∧
        bhattKernelX P 2 0 = (1 / 3 : ℝ) * (2 : ℝ) ^ (-d_delta δ) := by
      have h02 : bhattKernelX P 0 2 = (1 / 3 : ℝ) * (2 : ℝ) ^ (-d_delta δ) := by
        unfold bhattKernelX
        rw [Fintype.sum_prod_type]
        have hz : ∀ y : Fin 2, ∑ z : Fin 2, Real.sqrt (P.pmf (0, (y, z)) * P.pmf (2, (y, z))) =
            (1 / 3 : ℝ) * Real.sqrt (W.trans 0 y * W.trans 2 y) := fun y => by
          rw [Fin.sum_univ_two]
          have h0 : Real.sqrt (((1 / 3 : ℝ) * W.trans 0 y * (1 - q)) * ((1 / 3 : ℝ) * W.trans 2 y * (1 - q))) =
              (1 / 3 : ℝ) * (1 - q) * Real.sqrt (W.trans 0 y * W.trans 2 y) := by
            have : ((1 / 3 : ℝ) * W.trans 0 y * (1 - q)) * ((1 / 3 : ℝ) * W.trans 2 y * (1 - q)) =
                ((1 / 3 : ℝ) * (1 - q)) ^ 2 * (W.trans 0 y * W.trans 2 y) := by ring
            rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
          have h1 : Real.sqrt (((1 / 3 : ℝ) * W.trans 0 y * q) * ((1 / 3 : ℝ) * W.trans 2 y * q)) =
              (1 / 3 : ℝ) * q * Real.sqrt (W.trans 0 y * W.trans 2 y) := by
            have : ((1 / 3 : ℝ) * W.trans 0 y * q) * ((1 / 3 : ℝ) * W.trans 2 y * q) =
                ((1 / 3 : ℝ) * q) ^ 2 * (W.trans 0 y * W.trans 2 y) := by ring
            rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp only [P, P_3x4, W, if_neg h01, ↓reduceIte]
          linarith
        simp_rw [hz, ← Finset.mul_sum, Fin.sum_univ_two]
        have hsumW : Real.sqrt (W.trans 0 0 * W.trans 2 0) + Real.sqrt (W.trans 0 1 * W.trans 2 1) =
            2 * Real.sqrt (δ * (1 - δ)) := by
          simp [W, W_delta, mul_comm]; ring
        rw [hsumW]
        have h1δ : 0 < 1 - δ := by linarith
        congr 1; unfold d_delta; rw [neg_neg, two_rpow_log2 (by positivity)]
      refine ⟨h02, ?_⟩
      rw [← h02]; unfold bhattKernelX; exact Finset.sum_congr rfl fun yz _ => by rw [mul_comm]
    have hinner_x : ∀ x : Fin n → Fin 3,
        (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
          ∏ i : Fin n, bhattKernelX P (x i) (x' i)) ≤
        (1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (E_x - γ)) := by
      intro x
      set j := hammingWtBool (uOf x)
      have hj : j ≤ n := by unfold j hammingWtBool; exact le_trans (Finset.card_filter_le _ _) (by simp)
      by_cases hkj : 0 < k_of j
      · have hH_spec := Classical.choose_spec (hkj_props j hj hkj).2.2
        have hH_eq : H_of j = Classical.choose (hkj_props j hj hkj).2.2 := dif_pos ⟨hj, hkj⟩
        have hm_ge := (hkj_props j hj hkj).1
        have h2k_le := (hkj_props j hj hkj).2.1
        let diffOf : (Fin n → Fin 3) → (Fin (n - j) → ZMod 2) := fun x' r =>
          (if x' ((nonOneFin (uOf x)).symm r).val = 2 then (1 : ZMod 2) else 0) - bOf x r
        have hcomp_props : ∀ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
            diffOf x' ≠ 0 ∧
            (∀ r : Fin (s_of j), ∑ i : Fin (n - j), H_of j r i * diffOf x' i = 0) ∧
            ∏ i : Fin n, bhattKernelX P (x i) (x' i) ≤
              (1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(((n - j : ℕ) : ℝ) * α) * d_delta δ) := by
          intro x' hx'
          rcases Finset.mem_filter.mp hx' with ⟨_, hne, hfx⟩
          obtain ⟨hu_eq, hker⟩ := hf₁_eq_imp x x' hfx
          have hdiff_nz : diffOf x' ≠ 0 := by
            intro h0; apply hne; funext i
            by_cases h1 : x i = 1
            · have hu1 : uOf x i = true := by simp [uOf, h1]
              have hu1' : uOf x' i = true := (congrFun hu_eq i).trans hu1
              have : x' i = 1 := by simpa [uOf] using hu1'
              rw [h1, this]
            · have hu0 : uOf x i = false := by simp [uOf, h1]
              have hu0' : uOf x' i = false := (congrFun hu_eq i).trans hu0
              have h1' : x' i ≠ 1 := by simpa [uOf] using hu0'
              set r := nonOneFin (uOf x) ⟨i, hu0⟩
              have hr0 := congrFun h0 r
              dsimp only [diffOf, bOf, r] at hr0
              simp only [Equiv.symm_apply_apply] at hr0
              have heq_if : (if x' i = 2 then (1 : ZMod 2) else 0) = (if x i = 2 then (1 : ZMod 2) else 0) :=
                sub_eq_zero.mp hr0
              generalize hxi : x i = a; generalize hxi' : x' i = b
              fin_cases a <;> fin_cases b <;> simp_all
          refine ⟨hdiff_nz, hker, ?_⟩
          have hwt_ge : ((n - j : ℕ) : ℝ) * α ≤
              ((Finset.univ.filter fun r : Fin (n - j) => diffOf x' r = 1).card : ℝ) := by
            rw [hH_eq] at hker; exact hH_spec.2 (diffOf x') hdiff_nz hker
          have hprod_eq : ∏ i : Fin n, bhattKernelX P (x i) (x' i) =
              (1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-((Finset.univ.filter fun r : Fin (n - j) => diffOf x' r = 1).card : ℝ) * d_delta δ) := by
            have hcoord : ∀ i : Fin n, bhattKernelX P (x i) (x' i) =
                (1 / 3 : ℝ) * (if x i = x' i then 1 else (2 : ℝ) ^ (-d_delta δ)) := fun i => by
              by_cases hxi : x i = x' i
              · rw [hxi, if_pos rfl, mul_one, hKX_self]
              · rw [if_neg hxi]
                have hnot1 : x i ≠ 1 ∧ x' i ≠ 1 := by
                  constructor
                  · intro h1; have hu1' : uOf x' i = true := (congrFun hu_eq i).trans (show uOf x i = true by simp [uOf, h1])
                    have hx'1 : x' i = 1 := by simpa [uOf] using hu1'
                    exact hxi (h1.trans hx'1.symm)
                  · intro h1'; have hu1 : uOf x i = true := (congrFun hu_eq.symm i).trans (show uOf x' i = true by simp [uOf, h1'])
                    have hx1 : x i = 1 := by simpa [uOf] using hu1
                    exact hxi (hx1.trans h1'.symm)
                generalize hx0 : x i = a; generalize hx'0 : x' i = b
                fin_cases a <;> fin_cases b <;> simp_all [hKX_02.1, hKX_02.2]
            simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1
            rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
            have hdiff_card : (Finset.univ.filter fun i : Fin n => ¬ x i = x' i).card =
                (Finset.univ.filter fun r : Fin (n - j) => diffOf x' r = 1).card := by
              refine Finset.card_bij (fun i hi => nonOneFin (uOf x) ⟨i, by
                  have hne_i : x i ≠ x' i := (Finset.mem_filter.mp hi).2
                  have hnot1 : x i ≠ 1 := fun h1 => by
                    have hu1' : uOf x' i = true := (congrFun hu_eq i).trans (show uOf x i = true by simp [uOf, h1])
                    have hx'1 : x' i = 1 := by simpa [uOf] using hu1'
                    exact hne_i (h1.trans hx'1.symm)
                  simp [uOf, hnot1]⟩)
                (fun i hi => by
                  have hne_i : x i ≠ x' i := (Finset.mem_filter.mp hi).2
                  have hnot1 : x i ≠ 1 := fun h1 => by
                    have hu1' : uOf x' i = true := (congrFun hu_eq i).trans (show uOf x i = true by simp [uOf, h1])
                    have hx'1 : x' i = 1 := by simpa [uOf] using hu1'
                    exact hne_i (h1.trans hx'1.symm)
                  have hnot1' : x' i ≠ 1 := fun h1' => by
                    have hu1 : uOf x i = true := (congrFun hu_eq.symm i).trans (show uOf x' i = true by simp [uOf, h1'])
                    have hx1 : x i = 1 := by simpa [uOf] using hu1
                    exact hne_i (hx1.trans h1'.symm)
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  dsimp only [diffOf, bOf]; simp only [Equiv.symm_apply_apply]
                  generalize hx0 : x i = a; generalize hx'0 : x' i = b
                  fin_cases a <;> fin_cases b <;> simp_all)
                (fun i₁ _ i₂ _ heq => congrArg Subtype.val ((nonOneFin (uOf x)).injective heq))
                (fun r hr => by
                  set i := ((nonOneFin (uOf x)).symm r).val
                  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [i]⟩
                  have h1 := (Finset.mem_filter.mp hr).2
                  dsimp only [diffOf, bOf] at h1
                  intro heq; dsimp only [i] at heq; rw [heq] at h1; simp at h1)
            rw [hdiff_card, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
          rw [hprod_eq]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (by positivity)
        have hcard_comp : ((Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x)).card : ℝ) ≤
            2 * (2 : ℝ) ^ (k_of j) := by
          have hinj : Set.InjOn diffOf (Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x) : Set (Fin n → Fin 3)) := by
            intro x₁ hx₁ x₂ hx₂ heq
            have hu1 := (hf₁_eq_imp x x₁ (Finset.mem_filter.mp hx₁).2.2).1
            have hu2 := (hf₁_eq_imp x x₂ (Finset.mem_filter.mp hx₂).2.2).1
            funext i
            by_cases h1 : x i = 1
            · have h11 : x₁ i = 1 := by simpa [uOf] using ((congrFun hu1 i).trans (show uOf x i = true by simp [uOf, h1]))
              have h12 : x₂ i = 1 := by simpa [uOf] using ((congrFun hu2 i).trans (show uOf x i = true by simp [uOf, h1]))
              rw [h11, h12]
            · have hu0 : uOf x i = false := by simp [uOf, h1]
              have h1_1 : x₁ i ≠ 1 := by simpa [uOf] using ((congrFun hu1 i).trans hu0)
              have h1_2 : x₂ i ≠ 1 := by simpa [uOf] using ((congrFun hu2 i).trans hu0)
              set r := nonOneFin (uOf x) ⟨i, hu0⟩
              have hr := congrFun heq r
              dsimp only [diffOf, r] at hr; simp only [Equiv.symm_apply_apply] at hr
              have hif := sub_left_inj.mp hr
              generalize h1v : x₁ i = a; generalize h2v : x₂ i = b
              fin_cases a <;> fin_cases b <;> simp_all
          have hle_nat : (Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x)).card ≤
              (Finset.univ.filter fun c : Fin (n - j) → ZMod 2 =>
                c ≠ 0 ∧ ∀ r : Fin (s_of j), ∑ i : Fin (n - j), H_of j r i * c i = 0).card :=
            Finset.card_le_card_of_injOn diffOf
              (fun x' hx' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp_props x' hx').1, (hcomp_props x' hx').2.1⟩)
              hinj
          have hle_r : ((Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x)).card : ℝ) ≤
              ((Finset.univ.filter fun c : Fin (n - j) → ZMod 2 =>
                c ≠ 0 ∧ ∀ r : Fin (s_of j), ∑ i : Fin (n - j), H_of j r i * c i = 0).card : ℝ) :=
            Nat.cast_le.mpr hle_nat
          rw [hH_eq] at hle_r
          exact le_trans hle_r hH_spec.1
        calc (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
              ∏ i : Fin n, bhattKernelX P (x i) (x' i))
            ≤ ∑ _x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
                (1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(((n - j : ℕ) : ℝ) * α) * d_delta δ) :=
              Finset.sum_le_sum fun x' hx' => (hcomp_props x' hx').2.2
          _ = ((Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x)).card : ℝ) *
                ((1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(((n - j : ℕ) : ℝ) * α) * d_delta δ)) := by simp
          _ ≤ (2 * (2 : ℝ) ^ (k_of j)) *
                ((1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(((n - j : ℕ) : ℝ) * α) * d_delta δ)) :=
              mul_le_mul_of_nonneg_right hcard_comp (by positivity)
          _ ≤ (2 * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * ε))) *
                ((1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(((n - j : ℕ) : ℝ) * α) * d_delta δ)) := by
              gcongr
          _ ≤ (1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (E_x - γ)) := by
              have h8_le : 8 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * γ) := by
                have hρ_le_γ : ρ ≤ γ / 2 := min_le_left _ _
                calc 8 * ((n : ℝ) + 1) ≤ 16 * ((n : ℝ) + 1) := by linarith
                  _ ≤ (2 : ℝ) ^ ((n : ℝ) * ρ) := h16_le
                  _ ≤ (2 : ℝ) ^ ((n : ℝ) * γ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
              have hpow_le : (2 : ℝ) ^ ((n : ℝ) * γ) * (2 : ℝ) ^ ((n : ℝ) * ε) *
                  (2 : ℝ) ^ (-(((n - j : ℕ) : ℝ) * α) * d_delta δ) ≤
                  (2 : ℝ) ^ (-(n : ℝ) * (E_x - γ)) := by
                rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
                refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                dsimp only [E_x]
                have : (n : ℝ) * (2 / 3 - Real.sqrt ε) * α * d_delta δ ≤ ((n - j : ℕ) : ℝ) * α * d_delta δ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_ge hα0.le) hd_pos.le
                linarith
              calc (2 * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * ε))) *
                    ((1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(((n - j : ℕ) : ℝ) * α) * d_delta δ))
                  = (1 / 3 : ℝ) ^ n * ((8 * ((n : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) * ε) *
                      (2 : ℝ) ^ (-(((n - j : ℕ) : ℝ) * α) * d_delta δ)) := by ring
                _ ≤ (1 / 3 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) * γ) * (2 : ℝ) ^ ((n : ℝ) * ε) *
                      (2 : ℝ) ^ (-(((n - j : ℕ) : ℝ) * α) * d_delta δ)) := by gcongr
                _ ≤ (1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (E_x - γ)) :=
                    mul_le_mul_of_nonneg_left hpow_le (by positivity)
      · have hs_le : s_of j ≤ n - j := Nat.min_le_left _ _
        have hs_eq : s_of j = n - j := by dsimp only [k_of] at hkj; omega
        have hH_id : H_of j = fun r i => if r.val = i.val then 1 else 0 := dif_neg (fun h => hkj h.2)
        have hempty : Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x' _ ⟨hne, hfx⟩
          obtain ⟨hu_eq, hker⟩ := hf₁_eq_imp x x' hfx
          apply hne; funext i
          by_cases h1 : x i = 1
          · have hu1' : uOf x' i = true := (congrFun hu_eq i).trans (show uOf x i = true by simp [uOf, h1])
            have : x' i = 1 := by simpa [uOf] using hu1'
            rw [h1, this]
          · have hu0 : uOf x i = false := by simp [uOf, h1]
            have h1' : x' i ≠ 1 := by simpa [uOf] using ((congrFun hu_eq i).trans hu0)
            set r : Fin (n - j) := nonOneFin (uOf x) ⟨i, hu0⟩
            have hr := hker ⟨r.val, by rw [show s_of (hammingWtBool (uOf x)) = n - j from hs_eq]; exact r.isLt⟩
            rw [hH_id] at hr
            have hsum_single : (∑ k : Fin (n - j), (if r.val = k.val then (1 : ZMod 2) else 0) *
                ((if x' ((nonOneFin (uOf x)).symm k).val = 2 then (1 : ZMod 2) else 0) - bOf x k)) =
                (if x' i = 2 then (1 : ZMod 2) else 0) - (if x i = 2 then (1 : ZMod 2) else 0) := by
              rw [Finset.sum_eq_single r]
              · simp [bOf, r]
              · intro k _ hne_k; have : r.val ≠ k.val := fun h => hne_k (Fin.ext h).symm; simp [this]
              · intro h'; exact absurd (Finset.mem_univ r) h'
            rw [hsum_single] at hr
            have heq_if := sub_eq_zero.mp hr
            exact (fin3_eq_of_ne_one_of_eq_two (x i) (x' i) h1 h1' heq_if).symm
        rw [hempty, Finset.sum_empty]; positivity
    calc (∑ x : Fin n → Fin 3, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
          ∏ i : Fin n, bhattKernelX P (x i) (x' i))
        ≤ ∑ _x : Fin n → Fin 3, (1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (E_x - γ)) :=
          Finset.sum_le_sum fun x _ => hinner_x x
      _ = (3 : ℝ) ^ n * ((1 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (E_x - γ))) := by
          simp [Finset.sum_const, Fintype.card_fun, Fintype.card_fin]
      _ = (2 : ℝ) ^ (-(n : ℝ) * (E_x - γ)) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  have h1_le : (2 : ℝ) ^ (-(n : ℝ) * binaryKL (1 / 16) q) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have : E_tgt ≤ binaryKL (1 / 16) q := min_le_right _ _; nlinarith)
  have h2_le : (2 : ℝ) ^ (-(n : ℝ) * (E_x - γ)) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have : E_tgt ≤ E_x := min_le_left _ _; nlinarith)
  linarith

/-- **Theorem 4(b) (Structured two-encoder binning achievability on `P'_{δ,q}`):**
    For `0 < δ < 1/2` and `0 < q < 1/16`, the high-rate corner exponent satisfies
    `min (d_delta δ / 3) (binaryKL (1 / 16) q) ≤ swCornerLimit (P_3x4 δ q)`. -/
theorem thm4b_structured_binning (δ q : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hq0 : 0 < q) (hq1 : q < 1 / 16) :
    min (d_delta δ / 3) (binaryKL (1 / 16) q) ≤
      swCornerLimit (P_3x4 δ q hδ0 hδ1 hq0 (by linarith)) := by
  let P := P_3x4 δ q hδ0 hδ1 hq0 hq1
  have hPpos : ∀ x yz, 0 < P.pmf (x, yz) := P_3x4_pos δ q hδ0 hδ1 hq0 hq1
  have hd_pos : 0 < d_delta δ := by
    unfold d_delta
    have h1δ : 0 < 1 - δ := by linarith
    have hlt : 2 * Real.sqrt (δ * (1 - δ)) < 1 := by
      have hsq : (2 * Real.sqrt (δ * (1 - δ))) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg (δ * (1 - δ))]
    have hpos : 0 < 2 * Real.sqrt (δ * (1 - δ)) := by positivity
    have hlog : log2 (2 * Real.sqrt (δ * (1 - δ))) < 0 := by
      unfold log2; exact div_neg_of_neg_of_pos (Real.log_neg hpos hlt) (Real.log_pos one_lt_two)
    linarith
  have hinv_one : invBinaryEntropy 1 = 1 / 2 := by
    have hhalf : binaryEntropy (1 / 2) = 1 := by
      unfold binaryEntropy negPLogP
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      have hlog : log2 (1 / 2 : ℝ) = -1 := by
        have : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        rw [this, log2_two_rpow]
      rw [h12, if_neg (by norm_num), hlog]; ring
    exact (congrArg invBinaryEntropy hhalf.symm).trans (invBinaryEntropy_binaryEntropy (by norm_num) le_rfl)
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hcont := Metric.continuousOn_iff.mp invBinaryEntropy_continuousOn 1 ⟨by norm_num, le_rfl⟩
    (η / (4 * d_delta δ)) (by positivity)
  obtain ⟨δ_c, hδc_pos, hδc⟩ := hcont
  set ε := min (1 / 100 : ℝ) (min (δ_c / 4) (min (η / 4) ((η / (4 * (d_delta δ + 1))) ^ 2)))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (sq_pos_of_pos (div_pos hη (by positivity)))))
  have hε_le_100 : ε ≤ 1 / 100 := min_le_left _ _
  have hfin := thm4b_structured_binning_finite δ q hδ0 hδ1 hq0 hq1 hε_pos hε_le_100
  have hα_ge : 1 / 2 - η / (4 * d_delta δ) ≤ invBinaryEntropy (1 - 2 * ε) := by
    have hmem : 1 - 2 * ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hdist : dist (1 - 2 * ε) 1 < δ_c := by
      rw [Real.dist_eq, show (1 - 2 * ε) - 1 = -(2 * ε) by ring, abs_neg, abs_of_pos (by linarith)]
      have : ε ≤ δ_c / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hval := hδc (1 - 2 * ε) hmem hdist
    rw [hinv_one, Real.dist_eq, abs_lt] at hval
    linarith
  have hα_le_half : invBinaryEntropy (1 - 2 * ε) ≤ 1 / 2 :=
    (invBinaryEntropy_mem_Icc (by linarith) (by linarith)).2
  have hsqrtε_le : Real.sqrt ε ≤ η / (4 * (d_delta δ + 1)) := by
    have hsq : ε ≤ (η / (4 * (d_delta δ + 1))) ^ 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hε_le_η : ε ≤ η / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hEx_ge : d_delta δ / 3 - η ≤
      d_delta δ * (2 / 3 - Real.sqrt ε) * invBinaryEntropy (1 - 2 * ε) - ε := by
    have h1 : d_delta δ / 3 - η / 6 ≤ d_delta δ * (2 / 3) * invBinaryEntropy (1 - 2 * ε) := by
      have := mul_le_mul_of_nonneg_left hα_ge (by positivity : (0 : ℝ) ≤ d_delta δ * (2 / 3))
      have hcancel : d_delta δ * (2 / 3) * (1 / 2 - η / (4 * d_delta δ)) = d_delta δ / 3 - η / 6 := by
        field_simp [hd_pos.ne']; ring
      linarith
    have h2 : d_delta δ * Real.sqrt ε * invBinaryEntropy (1 - 2 * ε) ≤ η / 4 := by
      have hα_nn : 0 ≤ invBinaryEntropy (1 - 2 * ε) := (invBinaryEntropy_mem_Icc (by linarith) (by linarith)).1
      calc d_delta δ * Real.sqrt ε * invBinaryEntropy (1 - 2 * ε)
          ≤ d_delta δ * Real.sqrt ε * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = d_delta δ * Real.sqrt ε := mul_one _
        _ ≤ (d_delta δ + 1) * (η / (4 * (d_delta δ + 1))) :=
            mul_le_mul (by linarith) hsqrtε_le (Real.sqrt_nonneg _) (by positivity)
        _ = η / 4 := by field_simp [(by positivity : (0 : ℝ) < d_delta δ + 1).ne']
    linarith
  have hle_cor : slepianWolfErrorExponent P (log2 3 - ε) (3 / 2) ≤ swCornerLimit P := by
    unfold swCornerLimit
    have hbdd : BddAbove {v : ℝ | ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ r₁ < log2 (Fintype.card (Fin 3) : ℝ) ∧
        0 ≤ r₂ ∧ r₂ < log2 (Fintype.card (Fin 2 × Fin 2) : ℝ) ∧ v = slepianWolfErrorExponent P r₁ r₂} := by
      set pmin := Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 3 × (Fin 2 × Fin 2) => P.pmf p)
      refine ⟨-log2 pmin, ?_⟩
      rintro _ ⟨r₁, r₂, hr₁0, hr₁lt, _, _, rfl⟩
      exact le_trans (slepianWolfErrorExponent_le_siErrorExponent P hPpos hr₁0 hr₁lt)
        (siErrorExponent_le_neg_log_min P hPpos hr₁0 hr₁lt)
    have hlog3_gt1 : (1 : ℝ) < log2 3 := by
      unfold log2; rw [one_lt_div (Real.log_pos one_lt_two)]
      exact Real.log_lt_log two_pos (by norm_num)
    have hR₁_lt : log2 3 - ε < log2 (Fintype.card (Fin 3) : ℝ) := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith
    have hR₂_lt : (3 / 2 : ℝ) < log2 (Fintype.card (Fin 2 × Fin 2) : ℝ) := by
      have h4 : (Fintype.card (Fin 2 × Fin 2) : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, log2_two_rpow]; norm_num
    exact le_csSup hbdd ⟨log2 3 - ε, 3 / 2, by linarith, hR₁_lt, by norm_num, hR₂_lt, rfl⟩
  have hmin_ge : min (d_delta δ / 3) (binaryKL (1 / 16) q) - η ≤
      min (binaryKL (1 / 16) q) (d_delta δ * (2 / 3 - Real.sqrt ε) * invBinaryEntropy (1 - 2 * ε) - ε) := by
    refine le_min ?_ ?_
    · linarith [min_le_right (d_delta δ / 3) (binaryKL (1 / 16) q)]
    · exact le_trans (sub_le_sub_right (min_le_left _ _) η) hEx_ge
  linarith

/-- **Theorem 4(c) exact corner equality:** whenever `4 e_delta δ ≤ d_delta δ` and
    `d_delta δ / 3 ≤ binaryKL (1 / 16) q`, the high-rate corner exponent of `P'_{δ,q}` equals
    `d_delta δ / 3 = hatE1 (P'_{δ,q})`. -/
theorem thm4c_exact_corner (δ q : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hq0 : 0 < q) (hq1 : q < 1 / 16)
    (hde : 4 * e_delta δ ≤ d_delta δ)
    (hq_dom : d_delta δ / 3 ≤ binaryKL (1 / 16) q) :
    swCornerLimit (P_3x4 δ q hδ0 hδ1 hq0 (by linarith)) = d_delta δ / 3 ∧
      swCornerLimit (P_3x4 δ q hδ0 hδ1 hq0 (by linarith)) =
        hatE1 (P_3x4 δ q hδ0 hδ1 hq0 (by linarith)) := by
  let P := P_3x4 δ q hδ0 hδ1 hq0 (by linarith)
  have hlb := thm4b_structured_binning δ q hδ0 hδ1 hq0 hq1
  rw [min_eq_left hq_dom] at hlb
  have hub : swCornerLimit P ≤ d_delta δ / 3 := by
    unfold swCornerLimit
    refine csSup_le ?_ ?_
    · exact ⟨slepianWolfErrorExponent P 0 0, 0, 0, le_rfl, by
        simp only [Fintype.card_fin, Nat.cast_ofNat]; unfold log2; exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two),
        le_rfl, by simp only [Fintype.card_prod, Fintype.card_fin]; norm_num; unfold log2; exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two), rfl⟩
    · rintro _ ⟨R₁, R₂, hR₁0, hR₁lt, _, _, rfl⟩
      have hR₁lt' : R₁ < log2 3 := by simpa using hR₁lt
      exact thm4c_converse δ q hδ0 hδ1 hq0 (by linarith) hde hR₁0 hR₁lt'
  have heq : swCornerLimit P = d_delta δ / 3 := le_antisymm hub hlb
  have hPpos : ∀ x yz, 0 < P.pmf (x, yz) := fun x yz => P_3x4_pos δ q hδ0 hδ1 hq0 (by linarith) x yz
  have hhat : hatE1 P = d_delta δ / 3 := by
    rw [(lem_envelope_equiv P hPpos).1]
    have hPfst : P.fst = ProbDist.uniform := by
      cases h : P.fst with | mk pmf nn s1 =>
      simp only [ProbDist.uniform]; congr 1; funext x
      have hx : P.fst.pmf x = 1 / 3 := by
        change ∑ yz : Fin 2 × Fin 2, P.pmf (x, yz) = 1 / 3
        rw [Fintype.sum_prod_type]
        have hz : ∀ y' : Fin 2, ∑ z' : Fin 2,
            (1 / 3 : ℝ) * (W_delta δ hδ0 hδ1).trans x y' * (if z' = 1 then q else 1 - q) =
            (1 / 3 : ℝ) * (W_delta δ hδ0 hδ1).trans x y' := fun y' => by
          rw [Fin.sum_univ_two]; simp; ring
        simp_rw [P, P_3x4, hz, ← Finset.mul_sum, (W_delta δ hδ0 hδ1).sum_one x, mul_one]
      have hx' := congrArg (fun D : ProbDist (Fin 3) => D.pmf x) h
      simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith
    have hkl0 : klDivergence (ProbDist.uniform : ProbDist (Fin 3)) P.fst = 0 := by
      rw [hPfst]; unfold klDivergence log2; simp [div_self]
    have hquad_eq : channelQuadForm (condChannelYgivenX P hPpos) = channelQuadForm (W_delta δ hδ0 hδ1) := by
      funext p
      unfold channelQuadForm channelBhattDist bhattCoeff
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      congr 2
      rw [Fintype.sum_prod_type]
      have hterm : ∀ y : Fin 2,
          ∑ z : Fin 2, Real.sqrt ((condChannelYgivenX P hPpos).trans x (y, z) *
            (condChannelYgivenX P hPpos).trans x' (y, z)) =
          Real.sqrt ((W_delta δ hδ0 hδ1).trans x y * (W_delta δ hδ0 hδ1).trans x' y) := fun y => by
        have htr : ∀ a z, (condChannelYgivenX P hPpos).trans a (y, z) =
            (W_delta δ hδ0 hδ1).trans a y * (if z = 1 then q else 1 - q) := fun a z => by
          change P.pmf (a, (y, z)) / P.fst.pmf a = _
          rw [hPfst]; dsimp only [P, P_3x4, ProbDist.uniform]; norm_num; split_ifs <;> ring
        simp_rw [htr, Fin.sum_univ_two]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h0 : Real.sqrt (((W_delta δ hδ0 hδ1).trans x y * (1 - q)) * ((W_delta δ hδ0 hδ1).trans x' y * (1 - q))) =
            (1 - q) * Real.sqrt ((W_delta δ hδ0 hδ1).trans x y * (W_delta δ hδ0 hδ1).trans x' y) := by
          have : ((W_delta δ hδ0 hδ1).trans x y * (1 - q)) * ((W_delta δ hδ0 hδ1).trans x' y * (1 - q)) =
              (1 - q) ^ 2 * ((W_delta δ hδ0 hδ1).trans x y * (W_delta δ hδ0 hδ1).trans x' y) := by ring
          rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        have h1 : Real.sqrt (((W_delta δ hδ0 hδ1).trans x y * q) * ((W_delta δ hδ0 hδ1).trans x' y * q)) =
            q * Real.sqrt ((W_delta δ hδ0 hδ1).trans x y * (W_delta δ hδ0 hδ1).trans x' y) := by
          have : ((W_delta δ hδ0 hδ1).trans x y * q) * ((W_delta δ hδ0 hδ1).trans x' y * q) =
              q ^ 2 * ((W_delta δ hδ0 hδ1).trans x y * (W_delta δ hδ0 hδ1).trans x' y) := by ring
          rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq0.le]
        simp only [if_neg h01, ↓reduceIte]; linarith
      simp_rw [hterm]
    rw [hkl0, zero_add, hquad_eq, (thm4a_envelope_eval δ hδ0 hδ1 hde).1]
  exact ⟨heq, heq.trans hhat.symm⟩

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner
