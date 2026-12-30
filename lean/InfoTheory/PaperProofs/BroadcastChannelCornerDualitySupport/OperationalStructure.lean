import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Modulus
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CitedInputs

/-!
# Theorem 1 (`thm:structure`) and Corollary 1 (`cor:secrecy`)

Proves the non-asymptotic operational corner structure for any private-message broadcast code
(with independent uniform messages `(M₁, M₂)`, possibly randomized encoder `P_{X^n | M₁, M₂}`,
decoders `dec₁, dec₂`, and joint average error probability `P_e`), and deduces that weak secrecy
against receiver 1 is automatic at the corner (`R_{2,sec}*(W) = R₂*(W)`).
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- Helper: `I(A; B | C) = 0` whenever `P(a, b, c) * P(c) = P(a, c) * P(b, c)` for all `a, b, c`. -/
lemma condMutualInfo_eq_zero_of_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ))
    (h : ∀ a b c, P.pmf (a, b, c) * (P.map fun t => t.2.2).pmf c =
      (P.map fun t => (t.1, t.2.2)).pmf (a, c) * (P.map fun t => (t.2.1, t.2.2)).pmf (b, c)) :
    condMutualInfo P = 0 := by
  classical
  rw [condMutualInfo_eq_zero_iff]
  refine probDist_eq_of_toVec ?_
  funext ⟨a, b, c⟩
  unfold toVec condIndepDist
  dsimp only
  by_cases hc : (P.map fun t => t.2.2).pmf c = 0
  · rw [if_pos hc]
    have hle : P.pmf (a, b, c) ≤ (P.map fun t => t.2.2).pmf c := by
      unfold ProbDist.map
      have h1 : P.pmf (a, b, c) = if (a, b, c).2.2 = c then P.pmf (a, b, c) else 0 := by simp
      rw [h1]
      exact Finset.single_le_sum (f := fun t => if t.2.2 = c then P.pmf t else 0)
        (fun t _ => by split_ifs; exact P.nonneg t; exact le_rfl)
        (Finset.mem_univ (a, b, c))
    linarith [P.nonneg (a, b, c)]
  · rw [if_neg hc]
    exact (eq_div_iff hc).2 (h a b c)

/-! ### General (possibly randomized) private-message broadcast code -/

/-- A `(M₁, M₂, n)` private-message broadcast code with possibly randomized encoder
`enc : Fin M₁ → Fin M₂ → ProbDist (Fin n → X)` and deterministic decoders `dec₁, dec₂`. -/
structure RandBCCode {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (M₁ M₂ n : ℕ) where
  hM₁ : 0 < M₁
  hM₂ : 0 < M₂
  enc : Fin M₁ → Fin M₂ → ProbDist (Fin n → X)
  dec₁ : (Fin n → Y₁) → Fin M₁
  dec₂ : (Fin n → Y₂) → Fin M₂

/-- Convert a deterministic broadcast code (as in `IsBCAchievable`) into a `RandBCCode`. -/
noncomputable def detBCCode {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] {M₁ M₂ n : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc : Fin M₁ → Fin M₂ → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂) :
    RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n where
  hM₁ := hM₁
  hM₂ := hM₂
  enc m₁ m₂ := ProbDist.delta (enc m₁ m₂)
  dec₁ := dec₁
  dec₂ := dec₂

/-- Joint distribution of `((M₁, M₂), X^n, (Y₁^n, Y₂^n))` induced by a `RandBCCode` over `W^n`. -/
noncomputable def RandBCCode.joint {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ} (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    ProbDist ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) where
  pmf z :=
    ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * (code.enc z.1.1 z.1.2).pmf z.2.1 *
      (W.power n).trans z.2.1 z.2.2
  nonneg z := mul_nonneg (mul_nonneg (by positivity) ((code.enc z.1.1 z.1.2).nonneg z.2.1))
    ((W.power n).nonneg z.2.1 z.2.2)
  sum_one := by
    have hM12 : ((M₁ * M₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos code.hM₁ code.hM₂).ne'
    rw [Fintype.sum_prod_type]
    have hinner : ∀ m : Fin M₁ × Fin M₂, ∑ xy : (Fin n → X) × (Fin n → Y₁ × Y₂),
        1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf xy.1 * (W.power n).trans xy.1 xy.2 =
        1 / ((M₁ * M₂ : ℕ) : ℝ) := fun m => by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one,
        ← Finset.mul_sum, (code.enc m.1 m.2).sum_one, mul_one]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hM12

/-- Joint average error probability `P_e^{(n)} = Pr(dec₁(Y₁^n) ≠ M₁ ∨ dec₂(Y₂^n) ≠ M₂)`. -/
noncomputable def RandBCCode.avgError {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) : ℝ := by
  classical
  exact ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
    if code.dec₁ (fun i => (z.2.2 i).1) ≠ z.1.1 ∨ code.dec₂ (fun i => (z.2.2 i).2) ≠ z.1.2
    then (code.joint W).pmf z else 0

/-- Receiver-1 Fano term `ε_n := (1/n) (h₂(P_e) + P_e log₂ M₁)`. -/
noncomputable def fanoTerm (n M₁ : ℕ) (Pe : ℝ) : ℝ :=
  (binaryEntropy Pe + Pe * log2 (M₁ : ℝ)) / (n : ℝ)

lemma RandBCCode.avgError_nonneg {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    0 ≤ code.avgError W := by
  classical
  unfold avgError
  exact Finset.sum_nonneg fun z _ => by split_ifs; exact (code.joint W).nonneg z; exact le_rfl

lemma RandBCCode.avgError_le_one {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    code.avgError W ≤ 1 := by
  classical
  unfold avgError
  calc ∑ z, (if code.dec₁ (fun i => (z.2.2 i).1) ≠ z.1.1 ∨ code.dec₂ (fun i => (z.2.2 i).2) ≠ z.1.2
          then (code.joint W).pmf z else 0)
      ≤ ∑ z, (code.joint W).pmf z :=
        Finset.sum_le_sum fun z _ => by split_ifs; exact le_rfl; exact (code.joint W).nonneg z
    _ = 1 := (code.joint W).sum_one

/-- Unconditional Fano inequality using the joint error indicator `E = 1{M̂₁ ≠ M₁ ∨ M̂₂ ≠ M₂}`:
`H(M₁ | Y₁^n) ≤ h₂(P_e) + P_e * log₂ M₁` for ALL `P_e ∈ [0, 1]` (even if `P_e > 1/2`). -/
lemma RandBCCode.fano_joint_err {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    let J := code.joint W
    condEntropy (J.map fun z => (z.1.1, fun i => (z.2.2 i).1)) ≤
      binaryEntropy (code.avgError W) + code.avgError W * log2 (M₁ : ℝ) := by
  classical
  intro J
  -- Define indicator E : Ω → Bool for the joint error event
  let E : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) → Bool :=
    fun z => decide (code.dec₁ (fun i => (z.2.2 i).1) ≠ z.1.1 ∨
                     code.dec₂ (fun i => (z.2.2 i).2) ≠ z.1.2)
  let Y1 : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) → (Fin n → Y₁) :=
    fun z i => (z.2.2 i).1
  -- H(M₁ | Y₁^n) ≤ H(M₁, E | Y₁^n) = H(E | Y₁^n) + H(M₁ | Y₁^n, E) ≤ H(E) + H(M₁ | Y₁^n, E)
  -- And H(E) = h₂(P_e), while H(M₁ | Y₁^n, E = false) = 0 and H(M₁ | Y₁^n, E = true) ≤ log₂ M₁.
  let P_E : ProbDist Bool := J.map E
  have hPE_true : P_E.pmf true = code.avgError W := by
    simp only [P_E, ProbDist.map, RandBCCode.avgError, E]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : code.dec₁ (fun i => (z.2.2 i).1) ≠ z.1.1 ∨
                 code.dec₂ (fun i => (z.2.2 i).2) ≠ z.1.2
    · rw [if_pos h, if_pos (decide_eq_true h)]
    · rw [if_neg h, if_neg (by simp [h])]
  have hPE_false : P_E.pmf false = 1 - code.avgError W := by
    have hsum := P_E.sum_one
    rw [Fintype.sum_bool, hPE_true] at hsum
    linarith
  have hHE : shannonEntropy P_E = binaryEntropy (code.avgError W) := by
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool, hPE_true, hPE_false]
  -- Bound H(M₁ | Y₁^n) ≤ H(E) + H(M₁ | Y₁^n, E)
  let P_M1Y1 := J.map (fun z => (z.1.1, Y1 z))
  let P_M1EY1 := J.map (fun z => (z.1.1, (E z, Y1 z)))
  let P_EY1 := J.map (fun z => (E z, Y1 z))
  -- H(M₁, Y₁) ≤ H(M₁, E, Y₁)
  have hle1 : shannonEntropy P_M1Y1 ≤ shannonEntropy P_M1EY1 := by
    have hmap : P_M1Y1 = P_M1EY1.map (fun t => (t.1, t.2.2)) := by
      rw [map_comp_eq]; rfl
    rw [hmap]
    exact shannonEntropy_map_le _ _
  -- H(E, Y₁) - H(Y₁) ≤ H(E)
  have hle2 : shannonEntropy P_EY1 - shannonEntropy P_M1Y1.snd ≤ shannonEntropy P_E := by
    have hsub := shannonEntropy_subadd P_EY1
    have hfst : P_EY1.fst = P_E := by
      refine probDist_eq_of_toVec ?_; funext b
      simp only [toVec, ProbDist.fst, P_EY1, P_E, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (Y1 z)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    have hsnd : P_EY1.snd = P_M1Y1.snd := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, P_EY1, P_M1Y1, ProbDist.map]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (E z), Finset.sum_eq_single z.1.1]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [hfst, hsnd] at hsub
    linarith
  -- Now bound condEntropy P_M1EY1 ≤ P_E.pmf true * log₂ M₁
  have hce_bound : shannonEntropy P_M1EY1 - shannonEntropy P_EY1 ≤ code.avgError W * log2 (M₁ : ℝ) := by
    -- Express via condEntropy_eq_sum_condDist on P_EY1_M1 = P_M1EY1.map Prod.swap
    have hsnd_eq : P_M1EY1.snd = P_EY1 := by
      refine probDist_eq_of_toVec ?_; funext ey
      simp only [toVec, ProbDist.snd, P_M1EY1, P_EY1, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.1.1]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · simp
    have hce_eq : shannonEntropy P_M1EY1 - shannonEntropy P_EY1 =
        condEntropy ((P_M1EY1.map Prod.swap).map Prod.swap) := by
      have hss : (P_M1EY1.map Prod.swap).map Prod.swap = P_M1EY1 := by
        rw [map_comp_eq]; exact map_id_eq P_M1EY1
      rw [hss]; unfold condEntropy; rw [hsnd_eq]
    rw [hce_eq, condEntropy_eq_sum_condDist (P_M1EY1.map Prod.swap)]
    have hfst_swap : (P_M1EY1.map Prod.swap).fst = P_EY1 := by
      rw [fst_map_swap, hsnd_eq]
    -- Split sum over (b, y) : Bool × (Fin n → Y₁) into b = false (entropy = 0) and b = true (entropy ≤ log₂ M₁)
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse_zero : ∑ y : Fin n → Y₁,
        (if h : 0 < (P_M1EY1.map Prod.swap).fst.pmf (false, y) then
          (P_M1EY1.map Prod.swap).fst.pmf (false, y) * shannonEntropy (condDist (P_M1EY1.map Prod.swap) (false, y) h)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with h
      · -- When E = false, M₁ = dec₁ y a.s., so condDist is delta (dec₁ y), entropy = 0!
        have hdelta : condDist (P_M1EY1.map Prod.swap) (false, y) h = ProbDist.delta (code.dec₁ y) := by
          refine probDist_eq_of_toVec ?_
          funext m
          have hother : ∀ m' : Fin M₁, m' ≠ code.dec₁ y →
              (P_M1EY1.map Prod.swap).pmf ((false, y), m') = 0 := by
            intro m' hm'
            rw [map_comp_eq]
            simp only [ProbDist.map]
            refine Finset.sum_eq_zero fun z _ => ?_
            split_ifs with hcond
            · exfalso
              have h1 : E z = false := congr_arg (fun t => t.1.1) hcond
              have h2 : Y1 z = y := congr_arg (fun t => t.1.2) hcond
              have h3 : z.1.1 = m' := congr_arg Prod.snd hcond
              simp only [E, decide_eq_false_iff_not, not_or, not_ne_iff] at h1
              exact hm' (by rw [← h3, ← h2]; exact h1.1.symm)
            · rfl
          unfold toVec condDist ProbDist.delta
          by_cases hm : m = code.dec₁ y
          · subst hm; simp only [↓reduceIte]
            have hsum := (condDist (P_M1EY1.map Prod.swap) (false, y) h).sum_one
            have hzero : ∀ m' : Fin M₁, m' ≠ code.dec₁ y →
                (condDist (P_M1EY1.map Prod.swap) (false, y) h).pmf m' = 0 := fun m' hm' => by
              change (P_M1EY1.map Prod.swap).pmf ((false, y), m') / (P_M1EY1.map Prod.swap).fst.pmf (false, y) = 0
              rw [hother m' hm', zero_div]
            rw [Finset.sum_eq_single (code.dec₁ y) (fun m' _ hm' => hzero m' hm') (by simp)] at hsum
            exact hsum
          · simp only [hm, ↓reduceIte]
            rw [hother m hm, zero_div]
        rw [hdelta, shannonEntropy_delta, mul_zero]
      · rfl
    have htrue_le : ∑ y : Fin n → Y₁,
        (if h : 0 < (P_M1EY1.map Prod.swap).fst.pmf (true, y) then
          (P_M1EY1.map Prod.swap).fst.pmf (true, y) * shannonEntropy (condDist (P_M1EY1.map Prod.swap) (true, y) h)
        else 0) ≤ code.avgError W * log2 (M₁ : ℝ) := by
      haveI : Nonempty (Fin M₁) := ⟨⟨0, code.hM₁⟩⟩
      have hcard_eq : (Fintype.card (Fin M₁) : ℝ) = (M₁ : ℝ) := by simp
      calc ∑ y : Fin n → Y₁,
            (if h : 0 < (P_M1EY1.map Prod.swap).fst.pmf (true, y) then
              (P_M1EY1.map Prod.swap).fst.pmf (true, y) * shannonEntropy (condDist (P_M1EY1.map Prod.swap) (true, y) h)
            else 0)
          ≤ ∑ y : Fin n → Y₁, (P_M1EY1.map Prod.swap).fst.pmf (true, y) * log2 (M₁ : ℝ) := by
            refine Finset.sum_le_sum fun y _ => ?_
            split_ifs with h
            · refine mul_le_mul_of_nonneg_left ?_ h.le
              rw [← hcard_eq]; exact shannonEntropy_le_log2_card _
            · have h0 : (P_M1EY1.map Prod.swap).fst.pmf (true, y) = 0 :=
                le_antisymm (not_lt.mp h) ((P_M1EY1.map Prod.swap).fst.nonneg _)
              simp [h0]
        _ = (∑ y : Fin n → Y₁, P_EY1.pmf (true, y)) * log2 (M₁ : ℝ) := by
            rw [← Finset.sum_mul, hfst_swap]
        _ = P_E.pmf true * log2 (M₁ : ℝ) := by
            congr 1
            have hfst : P_EY1.fst = P_E := by
              refine probDist_eq_of_toVec ?_; funext b
              simp only [toVec, ProbDist.fst, P_EY1, P_E, ProbDist.map]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_eq_single (Y1 z)]
              · simp
              · intro y _ hy; simp [Ne.symm hy]
              · simp
            exact congr_arg (fun Q : ProbDist Bool => Q.pmf true) hfst
        _ = code.avgError W * log2 (M₁ : ℝ) := by rw [hPE_true]
    rw [hfalse_zero, add_zero]
    exact htrue_le
  unfold condEntropy
  linarith

/-! ### Marginals, Markov chains, and Theorem 1 (`thm:structure`) -/

/-- The `(X^n, Y₁^n)` marginal of `code.joint W` equals `((marginalFst W).power n).joint P_{X^n}`. -/
lemma RandBCCode.joint_X_Y1 {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    let J := code.joint W
    J.map (fun z => (z.2.1, fun i => (z.2.2 i).1)) =
      ((marginalFst W).power n).joint (J.map fun z => z.2.1) := by
  classical
  intro J
  refine probDist_eq_of_toVec ?_
  funext ⟨x, y1⟩
  simp only [toVec, ProbDist.map, DMC.joint, DMC.power, J, RandBCCode.joint, marginalFst]
  -- Pull out `∑ m1m2` and sum over y2 : Fin n → Y₂
  have hsum_y : ∑ y : Fin n → Y₁ × Y₂,
      (if (fun i => (y i).1) = y1 then ∏ i : Fin n, W.trans (x i) (y i) else 0) =
      ∏ i : Fin n, ∑ y2 : Y₂, W.trans (x i) (y1 i, y2) := by
    let e : (Fin n → Y₁ × Y₂) ≃ (Fin n → Y₁) × (Fin n → Y₂) :=
      { toFun := fun y => (fun i => (y i).1, fun i => (y i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.sum_equiv e (fun y => if (fun i => (y i).1) = y1 then ∏ i : Fin n, W.trans (x i) (y i) else 0)
      (fun p => if p.1 = y1 then ∏ i : Fin n, W.trans (x i) (p.1 i, p.2 i) else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
    · simp only [↓reduceIte]; exact (Fintype.prod_sum fun i y2 => W.trans (x i) (y1 i, y2)).symm
    · intro y1' _ hy; simp [hy]
    · simp
  -- Left-hand side
  rw [Fintype.sum_prod_type]
  have hlhs : ∀ m : Fin M₁ × Fin M₂,
      ∑ xy : (Fin n → X) × (Fin n → Y₁ × Y₂),
        (if (xy.1, fun i => (xy.2 i).1) = (x, y1) then
          1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf xy.1 * ∏ i : Fin n, W.trans (xy.1 i) (xy.2 i)
        else 0) =
      (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) *
        ∏ i : Fin n, ∑ y2 : Y₂, W.trans (x i) (y1 i, y2) := fun m => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [← hsum_y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : (fun i => (y i).1) = y1
      · simp [h]
      · simp [h]
    · intro x' _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      have : (x', fun i => (y i).1) ≠ (x, y1) := fun h => hx (congr_arg Prod.fst h)
      simp [this]
    · simp
  simp_rw [hlhs]
  rw [← Finset.sum_mul]
  congr 1
  -- Right-hand side marginal P_{X^n}(x)
  symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hW1 : ∑ y : Fin n → Y₁ × Y₂, ∏ i : Fin n, W.trans (x i) (y i) = 1 := (W.power n).sum_one x
    rw [hW1, mul_one]
  · intro x' _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hx]
  · simp

/-- The `M₁` marginal of `code.joint W` is uniform on `Fin M₁`. -/
lemma RandBCCode.joint_M1_uniform {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    haveI : Nonempty (Fin M₁) := ⟨⟨0, code.hM₁⟩⟩
    (code.joint W).map (fun z => z.1.1) = ProbDist.uniform := by
  classical
  haveI : Nonempty (Fin M₁) := ⟨⟨0, code.hM₁⟩⟩
  refine probDist_eq_of_toVec ?_
  funext m₁
  simp only [toVec, ProbDist.map, ProbDist.uniform, RandBCCode.joint]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m₁]
  · simp only [↓reduceIte]
    have hinner : ∀ m₂ : Fin M₂, ∑ xy : (Fin n → X) × (Fin n → Y₁ × Y₂),
        1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m₁ m₂).pmf xy.1 * (W.power n).trans xy.1 xy.2 =
        1 / ((M₁ * M₂ : ℕ) : ℝ) := fun m₂ => by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one,
        ← Finset.mul_sum, (code.enc m₁ m₂).sum_one, mul_one]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hM₂ : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr code.hM₂.ne'
    field_simp [hM₂]
  · intro m₁' _ hm₁
    refine Finset.sum_eq_zero fun m₂ _ => Finset.sum_eq_zero fun xy _ => ?_
    simp [hm₁]
  · simp

/-- The `(M₁, M₂)` marginal of `code.joint W` is uniform product `Unif(M₁) × Unif(M₂)`. -/
lemma RandBCCode.joint_M1M2_indep {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    mutualInfo ((code.joint W).map (fun z => (z.1.1, z.1.2))) = 0 := by
  classical
  haveI : Nonempty (Fin M₁) := ⟨⟨0, code.hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, code.hM₂⟩⟩
  rw [mutualInfo_eq_zero_iff_indep]
  have hM12 : (code.joint W).map (fun z => (z.1.1, z.1.2)) =
      (ProbDist.uniform (α := Fin M₁)).prod (ProbDist.uniform (α := Fin M₂)) := by
    refine probDist_eq_of_toVec ?_
    funext ⟨m₁, m₂⟩
    simp only [toVec, ProbDist.map, ProbDist.prod, ProbDist.uniform, RandBCCode.joint]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (m₁, m₂)]
    · simp only [↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one,
        ← Finset.mul_sum, (code.enc m₁ m₂).sum_one, mul_one]
      simp only [Fintype.card_fin, Nat.cast_mul, one_div, mul_inv]
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun xy _ => ?_
      simp [hm']
    · simp
  have hM12_ind : (ProbDist.uniform (α := Fin M₁)).prod (ProbDist.uniform (α := Fin M₂)) =
      ((ProbDist.uniform (α := Fin M₁)).prod (ProbDist.uniform (α := Fin M₂))).fst.prod
        ((ProbDist.uniform (α := Fin M₁)).prod (ProbDist.uniform (α := Fin M₂))).snd := by
    refine probDist_eq_of_toVec ?_; funext ⟨m₁, m₂⟩
    simp only [toVec, ProbDist.prod, ProbDist.fst, ProbDist.snd, ProbDist.uniform]
    have hM1n : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr code.hM₁.ne'
    have hM2n : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr code.hM₂.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM1n, hM2n]
  rw [hM12]; exact hM12_ind

/-- **Theorem 1 (`thm:structure`, Parts (a), (b), (d))**: Non-asymptotic operational bounds
on `I(X^n; Y₁^n | M₁)`, `I(M₂; Y₁^n)`, `I(M₂; K^n)`, and `H(K^n | Y₁^n)`. -/
theorem corner_structure_abd {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ} (hn : 0 < n)
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    let J := code.joint W
    let R₁ : ℝ := log2 (M₁ : ℝ) / (n : ℝ)
    let εn : ℝ := fanoTerm n M₁ (code.avgError W)
    let Y1 : _ → (Fin n → Y₁) := fun z i => (z.2.2 i).1
    let Kn : _ → (Fin n → RowClass W) := fun z i => kappa W (z.2.1 i)
    0 ≤ C₁ W - R₁ + εn ∧
    condMutualInfo (J.map fun z => (z.2.1, Y1 z, z.1.1)) ≤ (n : ℝ) * (C₁ W - R₁ + εn) ∧
    mutualInfo (J.map fun z => (z.1.2, Y1 z)) ≤ (n : ℝ) * (C₁ W - R₁ + εn) ∧
    mutualInfo (J.map fun z => (z.1.2, Kn z)) ≤ condEntropy (J.map fun z => (Kn z, z.1.1)) ∧
    condEntropy (J.map fun z => (Kn z, Y1 z)) ≤
      condEntropy (J.map fun z => (Kn z, z.1.1)) + (n : ℝ) * εn := by
  classical
  intro J R₁ εn Y1 Kn
  haveI : Nonempty (Fin M₁) := ⟨⟨0, code.hM₁⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  -- Fano: H(M₁ | Y₁^n) ≤ n * εn, hence I(M₁; Y₁^n) ≥ n * R₁ - n * εn
  have hfano : condEntropy (J.map fun z => (z.1.1, Y1 z)) ≤ (n : ℝ) * εn := by
    have h := code.fano_joint_err W
    unfold εn fanoTerm
    rwa [mul_div_cancel₀ _ hn_ne]
  have hHM1 : shannonEntropy (J.map fun z => z.1.1) = log2 (M₁ : ℝ) := by
    rw [code.joint_M1_uniform W]
    unfold shannonEntropy ProbDist.uniform
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr code.hM₁
    unfold negPLogP
    rw [if_neg (not_le.mpr (by positivity : (0 : ℝ) < 1 / (M₁ : ℝ)))]
    rw [log2_div_pos zero_lt_one hM1_pos]
    unfold log2
    simp only [Real.log_one, zero_div]
    field_simp [hM1_pos.ne']
    ring
  have hIM1_Y1 : (n : ℝ) * R₁ - (n : ℝ) * εn ≤ mutualInfo (J.map fun z => (z.1.1, Y1 z)) := by
    have hmi_eq : mutualInfo (J.map fun z => (z.1.1, Y1 z)) =
        shannonEntropy (J.map fun z => z.1.1) - condEntropy (J.map fun z => (z.1.1, Y1 z)) := by
      unfold mutualInfo condEntropy
      have hfst : (J.map fun z => (z.1.1, Y1 z)).fst = J.map fun z => z.1.1 := by
        refine probDist_eq_of_toVec ?_; funext m₁
        simp only [toVec, ProbDist.fst, ProbDist.map]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (Y1 z)]; simp; intro y _ hy; simp [Ne.symm hy]; simp
      rw [hfst]; ring
    rw [hmi_eq, hHM1]
    have hR1n : (n : ℝ) * R₁ = log2 (M₁ : ℝ) := by unfold R₁; field_simp [hn_ne]
    linarith
  -- I(X^n; Y₁^n) ≤ n * C₁ via dmcPower_mutualInfo_le_sum
  have hIX_Y1 : mutualInfo (J.map fun z => (z.2.1, Y1 z)) ≤ (n : ℝ) * C₁ W := by
    rw [code.joint_X_Y1 W]
    have hsub := dmcPower_mutualInfo_le_sum (marginalFst W) n (J.map fun z => z.2.1)
    calc mutualInfo (((marginalFst W).power n).joint (J.map fun z => z.2.1))
        ≤ ∑ i : Fin n, (marginalFst W).mutualInfo ((J.map fun z => z.2.1).map fun x => x i) := hsub
      _ ≤ ∑ _i : Fin n, C₁ W := Finset.sum_le_sum fun i _ => dmc_mutualInfo_le_capacity _ _
      _ = (n : ℝ) * C₁ W := by simp [Finset.sum_const, Fintype.card_fin]
  -- Markov chain M₁ - X^n - Y₁^n gives I(X^n; Y₁^n | M₁) = I(X^n; Y₁^n) - I(M₁; Y₁^n)
  -- Since H(Y₁^n | M₁, X^n) = H(Y₁^n | X^n) (channel is memoryless from X^n)
  have hmarkov_M1 : condMutualInfo (J.map fun z => (z.1.1, Y1 z, z.2.1)) = 0 := by
    refine condMutualInfo_eq_zero_of_mul _ fun m₁ y₁ x => ?_
    rw [map_comp_eq, map_comp_eq, map_comp_eq]
    simp only [Function.comp_def, ProbDist.map, J, RandBCCode.joint]
    -- Both sides factor as P(m₁, x) * W₁^n(y₁ | x) * P(x)
    have hW1 : ∀ x' : Fin n → X, ∑ y : Fin n → Y₁ × Y₂,
        (if (fun i => (y i).1) = y₁ then (W.power n).trans x' y else 0) =
        ((marginalFst W).power n).trans x' y₁ := fun x' => by
      let e : (Fin n → Y₁ × Y₂) ≃ (Fin n → Y₁) × (Fin n → Y₂) :=
        { toFun := fun y => (fun i => (y i).1, fun i => (y i).2)
          invFun := fun p i => (p.1 i, p.2 i)
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      unfold DMC.power marginalFst
      rw [Fintype.sum_equiv e (fun y => if (fun i => (y i).1) = y₁ then ∏ i : Fin n, W.trans (x' i) (y i) else 0)
        (fun p => if p.1 = y₁ then ∏ i : Fin n, W.trans (x' i) (p.1 i, p.2 i) else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y₁]
      · simp only [↓reduceIte]; exact (Fintype.prod_sum fun i y2 => W.trans (x' i) (y₁ i, y2)).symm
      · intro y1' _ hy; simp [hy]
      · simp
    -- Compute the 4 marginals directly
    have h_m1y1x : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
        (if (z.1.1, Y1 z, z.2.1) = (m₁, y₁, x) then
          1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
        else 0) =
        (∑ m₂ : Fin M₂, 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m₁ m₂).pmf x) *
          ((marginalFst W).power n).trans x y₁ := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m₁]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [← hW1 x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : Y1 ((m₁, m₂), x, y) = y₁
          · dsimp only [Y1] at hy ⊢; simp [hy]
          · dsimp only [Y1] at hy ⊢; simp [hy]
        · intro x' _ hx
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [hx]
        · simp
      · intro m₁' _ hm₁
        refine Finset.sum_eq_zero fun m₂ _ => Finset.sum_eq_zero fun xy _ => ?_
        simp [hm₁]
      · simp
    have h_m1x : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
        (if (z.1.1, z.2.1) = (m₁, x) then
          1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
        else 0) =
        ∑ m₂ : Fin M₂, 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m₁ m₂).pmf x := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m₁]
      · refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · simp only [↓reduceIte, ← Finset.mul_sum, (W.power n).sum_one, mul_one]
        · intro x' _ hx
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [hx]
        · simp
      · intro m₁' _ hm₁
        refine Finset.sum_eq_zero fun m₂ _ => Finset.sum_eq_zero fun xy _ => ?_
        simp [hm₁]
      · simp
    have h_y1x : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
        (if (Y1 z, z.2.1) = (y₁, x) then
          1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
        else 0) =
        (∑ m : Fin M₁ × Fin M₂, 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x) *
          ((marginalFst W).power n).trans x y₁ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [← hW1 x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : Y1 (m, x, y) = y₁
        · dsimp only [Y1] at hy ⊢; simp [hy]
        · dsimp only [Y1] at hy ⊢; simp [hy]
      · intro x' _ hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hx]
      · simp
    have h_x : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
        (if z.2.1 = x then
          1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
        else 0) =
        ∑ m : Fin M₁ × Fin M₂, 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m.1 m.2).pmf x := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [↓reduceIte, ← Finset.mul_sum, (W.power n).sum_one, mul_one]
      · intro x' _ hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hx]
      · simp
    rw [h_m1y1x, h_m1x, h_y1x, h_x]
    ring
  -- Chain rule identity: I(X^n; Y₁^n | M₁) = I(X^n; Y₁^n) - I(M₁; Y₁^n) + I(M₁; Y₁^n | X^n)
  have hchain_a : condMutualInfo (J.map fun z => (z.2.1, Y1 z, z.1.1)) =
      mutualInfo (J.map fun z => (z.2.1, Y1 z)) - mutualInfo (J.map fun z => (z.1.1, Y1 z)) +
        condMutualInfo (J.map fun z => (z.1.1, Y1 z, z.2.1)) := by
    unfold condMutualInfo mutualInfo
    simp only [map_comp_eq, Function.comp_def]
    -- Match all entropy terms via permutations
    have e1 : shannonEntropy (J.map fun z => (z.2.1, z.1.1)) =
        shannonEntropy (J.map fun z => (z.1.1, z.2.1)) := by
      rw [← shannonEntropy_swap]; rw [map_comp_eq]; rfl
    have e2 : shannonEntropy (J.map fun z => (Y1 z, z.1.1)) =
        shannonEntropy (J.map fun z => (z.1.1, Y1 z)) := by
      rw [← shannonEntropy_swap]; rw [map_comp_eq]; rfl
    have e3 : shannonEntropy (J.map fun z => (Y1 z, z.2.1)) =
        shannonEntropy (J.map fun z => (z.2.1, Y1 z)) := by
      rw [← shannonEntropy_swap]; rw [map_comp_eq]; rfl
    have e4 : shannonEntropy (J.map fun z => (z.2.1, Y1 z, z.1.1)) =
        shannonEntropy (J.map fun z => (z.1.1, Y1 z, z.2.1)) := by
      let e : (Fin n → X) × (Fin n → Y₁) × Fin M₁ ≃ Fin M₁ × (Fin n → Y₁) × (Fin n → X) :=
        { toFun := fun t => (t.2.2, t.2.1, t.1)
          invFun := fun t => (t.2.2, t.2.1, t.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have f1 : (J.map fun z => (z.2.1, Y1 z)).fst = J.map fun z => z.2.1 := by
      refine probDist_eq_of_toVec ?_; funext x
      simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (Y1 z)]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    have f2 : (J.map fun z => (z.2.1, Y1 z)).snd = J.map fun z => Y1 z := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.2.1]; simp; intro x _ hx; simp [Ne.symm hx]; simp
    have f3 : (J.map fun z => (z.1.1, Y1 z)).fst = J.map fun z => z.1.1 := by
      refine probDist_eq_of_toVec ?_; funext m
      simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (Y1 z)]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    have f4 : (J.map fun z => (z.1.1, Y1 z)).snd = J.map fun z => Y1 z := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.1.1]; simp; intro m _ hm; simp [Ne.symm hm]; simp
    rw [e1, e2, e3, e4, f1, f2, f3, f4]; ring
  have hpart_a : condMutualInfo (J.map fun z => (z.2.1, Y1 z, z.1.1)) ≤ (n : ℝ) * (C₁ W - R₁ + εn) := by
    rw [hchain_a, hmarkov_M1, add_zero]
    linarith
  have hnonneg : 0 ≤ C₁ W - R₁ + εn := by
    have hnn := condMutualInfo_nonneg (J.map fun z => (z.2.1, Y1 z, z.1.1))
    nlinarith
  -- Part (b): I(M₂; Y₁^n) ≤ I(M₂; Y₁^n | M₁) ≤ I(X^n; Y₁^n | M₁)
  -- Since I(M₁; M₂) = 0 and I(M₂; Y₁^n | M₁, X^n) = 0
  have hpart_b : mutualInfo (J.map fun z => (z.1.2, Y1 z)) ≤ (n : ℝ) * (C₁ W - R₁ + εn) := by
    -- I(M₂; Y₁^n) ≤ I(M₂; Y₁^n | M₁) since I(M₁; M₂) = 0:
    -- I(M₂; Y₁^n | M₁) - I(M₂; Y₁^n) = I(M₁; M₂ | Y₁^n) - I(M₁; M₂) = I(M₁; M₂ | Y₁^n) ≥ 0
    have h1 : mutualInfo (J.map fun z => (z.1.2, Y1 z)) ≤
        condMutualInfo (J.map fun z => (z.1.2, Y1 z, z.1.1)) := by
      have hid : condMutualInfo (J.map fun z => (z.1.2, Y1 z, z.1.1)) -
          mutualInfo (J.map fun z => (z.1.2, Y1 z)) =
          condMutualInfo (J.map fun z => (z.1.1, z.1.2, Y1 z)) -
          mutualInfo (J.map fun z => (z.1.1, z.1.2)) := by
        unfold condMutualInfo mutualInfo
        simp only [map_comp_eq, Function.comp_def]
        have e1 : shannonEntropy (J.map fun z => (z.1.2, z.1.1)) =
            shannonEntropy (J.map fun z => (z.1.1, z.1.2)) := by
          rw [← shannonEntropy_swap, map_comp_eq]; rfl
        have e2 : shannonEntropy (J.map fun z => (Y1 z, z.1.1)) =
            shannonEntropy (J.map fun z => (z.1.1, Y1 z)) := by
          rw [← shannonEntropy_swap, map_comp_eq]; rfl
        have e3 : shannonEntropy (J.map fun z => (z.1.2, Y1 z, z.1.1)) =
            shannonEntropy (J.map fun z => (z.1.1, z.1.2, Y1 z)) := by
          let e : Fin M₂ × (Fin n → Y₁) × Fin M₁ ≃ Fin M₁ × Fin M₂ × (Fin n → Y₁) :=
            { toFun := fun t => (t.2.2, t.1, t.2.1)
              invFun := fun t => (t.2.1, t.2.2, t.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
        have f1 : (J.map fun z => (z.1.2, Y1 z)).fst = J.map fun z => z.1.2 := by
          refine probDist_eq_of_toVec ?_; funext m
          simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single (Y1 z)]; simp; intro y _ hy; simp [Ne.symm hy]; simp
        have f2 : (J.map fun z => (z.1.2, Y1 z)).snd = J.map fun z => Y1 z := by
          refine probDist_eq_of_toVec ?_; funext y
          simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single z.1.2]; simp; intro m _ hm; simp [Ne.symm hm]; simp
        have f3 : (J.map fun z => (z.1.1, z.1.2)).fst = J.map fun z => z.1.1 := by
          refine probDist_eq_of_toVec ?_; funext m
          simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single z.1.2]
          · simp [Prod.ext_iff]
          · intro m2 _ hm; rw [if_neg fun h => hm (congr_arg Prod.snd h).symm]
          · simp
        have f4 : (J.map fun z => (z.1.1, z.1.2)).snd = J.map fun z => z.1.2 := by
          refine probDist_eq_of_toVec ?_; funext m
          simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single z.1.1]
          · simp [Prod.ext_iff]
          · intro m1 _ hm; rw [if_neg fun h => hm (congr_arg Prod.fst h).symm]
          · simp
        rw [e1, e2, e3, f1, f2, f3, f4]; ring
      have hind := code.joint_M1M2_indep W
      have hnn := condMutualInfo_nonneg (J.map fun z => (z.1.1, z.1.2, Y1 z))
      linarith
    -- I(M₂; Y₁^n | M₁) ≤ I(X^n; Y₁^n | M₁) via I(M₂; Y₁^n | M₁, X^n) = 0
    have hmarkov_M2 : condMutualInfo (J.map fun z => (z.1.2, Y1 z, (z.1.1, z.2.1))) = 0 := by
      refine condMutualInfo_eq_zero_of_mul _ fun m₂ y₁ ⟨m₁, x⟩ => ?_
      rw [map_comp_eq, map_comp_eq, map_comp_eq]
      simp only [Function.comp_def, ProbDist.map, J, RandBCCode.joint]
      have hW1 : ∀ x' : Fin n → X, ∑ y : Fin n → Y₁ × Y₂,
          (if (fun i => (y i).1) = y₁ then (W.power n).trans x' y else 0) =
          ((marginalFst W).power n).trans x' y₁ := fun x' => by
        let e : (Fin n → Y₁ × Y₂) ≃ (Fin n → Y₁) × (Fin n → Y₂) :=
          { toFun := fun y => (fun i => (y i).1, fun i => (y i).2)
            invFun := fun p i => (p.1 i, p.2 i)
            left_inv := fun _ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        simp only [DMC.power, marginalFst]
        rw [Fintype.sum_equiv e (fun y => if (fun i => (y i).1) = y₁ then ∏ i : Fin n, W.trans (x' i) (y i) else 0)
          (fun p => if p.1 = y₁ then ∏ i : Fin n, W.trans (x' i) (p.1 i, p.2 i) else 0) (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y₁]
        · simp only [↓reduceIte]; exact (Fintype.prod_sum fun i y2 => W.trans (x' i) (y₁ i, y2)).symm
        · intro y1' _ hy; simp [hy]
        · simp
      have h1 : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
          (if (z.1.2, Y1 z, z.1.1, z.2.1) = (m₂, y₁, m₁, x) then
            1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
          else 0) =
          (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m₁ m₂).pmf x) * ((marginalFst W).power n).trans x y₁ := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (m₁, m₂)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [← hW1 x, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : Y1 ((m₁, m₂), x, y) = y₁ <;> (dsimp only [Y1] at hy ⊢; simp [hy])
          · intro x' _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
          · simp
        · intro m' _ hm'
          refine Finset.sum_eq_zero fun xy _ => ?_
          have : ¬ (m'.2 = m₂ ∧ m'.1 = m₁) := fun ⟨h2, h1⟩ => hm' (Prod.ext h1 h2)
          simp only [Prod.mk.injEq]
          by_cases hc : m'.2 = m₂ ∧ Y1 (m', xy.1, xy.2) = y₁ ∧ m'.1 = m₁ ∧ xy.1 = x
          · exact (this ⟨hc.1, hc.2.2.1⟩).elim
          · simp [hc]
        · simp
      have h2 : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
          (if (z.1.2, z.1.1, z.2.1) = (m₂, m₁, x) then
            1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
          else 0) =
          1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m₁ m₂).pmf x := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (m₁, m₂)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · simp only [↓reduceIte, ← Finset.mul_sum, (W.power n).sum_one, mul_one]
          · intro x' _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
          · simp
        · intro m' _ hm'
          refine Finset.sum_eq_zero fun xy _ => ?_
          have : ¬ (m'.2 = m₂ ∧ m'.1 = m₁) := fun ⟨h2, h1⟩ => hm' (Prod.ext h1 h2)
          by_cases hc : (m'.2, m'.1, xy.1) = (m₂, m₁, x)
          · simp only [Prod.mk.injEq] at hc; exact (this ⟨hc.1, hc.2.1⟩).elim
          · simp [hc]
        · simp
      have h3 : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
          (if (Y1 z, z.1.1, z.2.1) = (y₁, m₁, x) then
            1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
          else 0) =
          (∑ m₂' : Fin M₂, 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m₁ m₂').pmf x) *
            ((marginalFst W).power n).trans x y₁ := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m₁]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₂' _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [← hW1 x, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : Y1 ((m₁, m₂'), x, y) = y₁ <;> (dsimp only [Y1] at hy ⊢; simp [hy])
          · intro x' _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
          · simp
        · intro m₁' _ hm₁
          refine Finset.sum_eq_zero fun m₂' _ => Finset.sum_eq_zero fun xy _ => by simp [hm₁]
        · simp
      have h4 : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
          (if (z.1.1, z.2.1) = (m₁, x) then
            1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * (W.power n).trans z.2.1 z.2.2
          else 0) =
          ∑ m₂' : Fin M₂, 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m₁ m₂').pmf x := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m₁]
        · refine Finset.sum_congr rfl fun m₂' _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · simp only [↓reduceIte, ← Finset.mul_sum, (W.power n).sum_one, mul_one]
          · intro x' _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
          · simp
        · intro m₁' _ hm₁
          refine Finset.sum_eq_zero fun m₂' _ => Finset.sum_eq_zero fun xy _ => by simp [hm₁]
        · simp
      rw [h1, h2, h3, h4]; ring
    -- I(X^n; Y₁^n | M₁) - I(M₂; Y₁^n | M₁) = I(X^n; Y₁^n | M₁, M₂) - I(M₂; Y₁^n | M₁, X^n) ≥ 0
    have h2 : condMutualInfo (J.map fun z => (z.1.2, Y1 z, z.1.1)) ≤
        condMutualInfo (J.map fun z => (z.2.1, Y1 z, z.1.1)) := by
      have hid : condMutualInfo (J.map fun z => (z.2.1, Y1 z, z.1.1)) -
          condMutualInfo (J.map fun z => (z.1.2, Y1 z, z.1.1)) =
          condMutualInfo (J.map fun z => (z.2.1, Y1 z, (z.1.1, z.1.2))) -
          condMutualInfo (J.map fun z => (z.1.2, Y1 z, (z.1.1, z.2.1))) := by
        unfold condMutualInfo
        simp only [map_comp_eq, Function.comp_def]
        have e1 : shannonEntropy (J.map fun z => (z.2.1, z.1.1, z.1.2)) =
            shannonEntropy (J.map fun z => (z.1.2, z.1.1, z.2.1)) := by
          let e : (Fin n → X) × Fin M₁ × Fin M₂ ≃ Fin M₂ × Fin M₁ × (Fin n → X) :=
            { toFun := fun t => (t.2.2, t.2.1, t.1)
              invFun := fun t => (t.2.2, t.2.1, t.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
        have e2 : shannonEntropy (J.map fun z => (z.2.1, Y1 z, z.1.1, z.1.2)) =
            shannonEntropy (J.map fun z => (z.1.2, Y1 z, z.1.1, z.2.1)) := by
          let e : (Fin n → X) × (Fin n → Y₁) × Fin M₁ × Fin M₂ ≃
              Fin M₂ × (Fin n → Y₁) × Fin M₁ × (Fin n → X) :=
            { toFun := fun t => (t.2.2.2, t.2.1, t.2.2.1, t.1)
              invFun := fun t => (t.2.2.2, t.2.1, t.2.2.1, t.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
        have e3 : shannonEntropy (J.map fun z => (Y1 z, z.1.1, z.1.2)) =
            shannonEntropy (J.map fun z => (z.1.2, Y1 z, z.1.1)) := by
          let e : (Fin n → Y₁) × Fin M₁ × Fin M₂ ≃ Fin M₂ × (Fin n → Y₁) × Fin M₁ :=
            { toFun := fun t => (t.2.2, t.1, t.2.1)
              invFun := fun t => (t.2.1, t.2.2, t.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
        have e4 : shannonEntropy (J.map fun z => (Y1 z, z.1.1, z.2.1)) =
            shannonEntropy (J.map fun z => (z.2.1, Y1 z, z.1.1)) := by
          let e : (Fin n → Y₁) × Fin M₁ × (Fin n → X) ≃ (Fin n → X) × (Fin n → Y₁) × Fin M₁ :=
            { toFun := fun t => (t.2.2, t.1, t.2.1)
              invFun := fun t => (t.2.1, t.2.2, t.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
        have e5 : shannonEntropy (J.map fun z => (z.1.1, z.1.2)) =
            shannonEntropy (J.map fun z => (z.1.2, z.1.1)) := by
          rw [← shannonEntropy_swap, map_comp_eq]; rfl
        have e6 : shannonEntropy (J.map fun z => (z.1.1, z.2.1)) =
            shannonEntropy (J.map fun z => (z.2.1, z.1.1)) := by
          rw [← shannonEntropy_swap, map_comp_eq]; rfl
        rw [e1, e2, e3, e4, e5, e6]; ring
      have hnn := condMutualInfo_nonneg (J.map fun z => (z.2.1, Y1 z, (z.1.1, z.1.2)))
      linarith
    exact h1.trans (h2.trans hpart_a)
  -- Part (d1): I(M₂; K^n) ≤ I(M₂; K^n | M₁) ≤ H(K^n | M₁)
  have hpart_d1 : mutualInfo (J.map fun z => (z.1.2, Kn z)) ≤
      condEntropy (J.map fun z => (Kn z, z.1.1)) := by
    have h1 : mutualInfo (J.map fun z => (z.1.2, Kn z)) ≤
        condMutualInfo (J.map fun z => (z.1.2, Kn z, z.1.1)) := by
      have hid : condMutualInfo (J.map fun z => (z.1.2, Kn z, z.1.1)) -
          mutualInfo (J.map fun z => (z.1.2, Kn z)) =
          condMutualInfo (J.map fun z => (z.1.1, z.1.2, Kn z)) -
          mutualInfo (J.map fun z => (z.1.1, z.1.2)) := by
        unfold condMutualInfo mutualInfo
        simp only [map_comp_eq, Function.comp_def]
        have e1 : shannonEntropy (J.map fun z => (z.1.2, z.1.1)) =
            shannonEntropy (J.map fun z => (z.1.1, z.1.2)) := by
          rw [← shannonEntropy_swap, map_comp_eq]; rfl
        have e2 : shannonEntropy (J.map fun z => (Kn z, z.1.1)) =
            shannonEntropy (J.map fun z => (z.1.1, Kn z)) := by
          rw [← shannonEntropy_swap, map_comp_eq]; rfl
        have e3 : shannonEntropy (J.map fun z => (z.1.2, Kn z, z.1.1)) =
            shannonEntropy (J.map fun z => (z.1.1, z.1.2, Kn z)) := by
          let e : Fin M₂ × (Fin n → RowClass W) × Fin M₁ ≃ Fin M₁ × Fin M₂ × (Fin n → RowClass W) :=
            { toFun := fun t => (t.2.2, t.1, t.2.1)
              invFun := fun t => (t.2.1, t.2.2, t.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
        have f1 : (J.map fun z => (z.1.2, Kn z)).fst = J.map fun z => z.1.2 := by
          refine probDist_eq_of_toVec ?_; funext m
          simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single (Kn z)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
        have f2 : (J.map fun z => (z.1.2, Kn z)).snd = J.map fun z => Kn z := by
          refine probDist_eq_of_toVec ?_; funext k
          simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single z.1.2]; simp; intro m _ hm; simp [Ne.symm hm]; simp
        have f3 : (J.map fun z => (z.1.1, z.1.2)).fst = J.map fun z => z.1.1 := by
          refine probDist_eq_of_toVec ?_; funext m
          simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single z.1.2]
          · simp [Prod.ext_iff]
          · intro m2 _ hm; rw [if_neg fun h => hm (congr_arg Prod.snd h).symm]
          · simp
        have f4 : (J.map fun z => (z.1.1, z.1.2)).snd = J.map fun z => z.1.2 := by
          refine probDist_eq_of_toVec ?_; funext m
          simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single z.1.1]
          · simp [Prod.ext_iff]
          · intro m1 _ hm; rw [if_neg fun h => hm (congr_arg Prod.fst h).symm]
          · simp
        rw [e1, e2, e3, f1, f2, f3, f4]; ring
      have hind := code.joint_M1M2_indep W
      have hnn := condMutualInfo_nonneg (J.map fun z => (z.1.1, z.1.2, Kn z))
      linarith
    have h2 : condMutualInfo (J.map fun z => (z.1.2, Kn z, z.1.1)) ≤
        condEntropy (J.map fun z => (Kn z, z.1.1)) := by
      -- I(M₂; K^n | M₁) = H(K^n | M₁) - H(K^n | M₁, M₂) ≤ H(K^n | M₁)
      have hce_nn : 0 ≤ condEntropy (J.map fun z => (Kn z, (z.1.2, z.1.1))) :=
        condEntropy_nonneg _
      unfold condMutualInfo condEntropy at hce_nn ⊢
      simp only [map_comp_eq, Function.comp_def] at hce_nn ⊢
      have e1 : shannonEntropy (J.map fun z => (Kn z, z.1.2, z.1.1)) =
          shannonEntropy (J.map fun z => (z.1.2, Kn z, z.1.1)) := by
        let e : (Fin n → RowClass W) × Fin M₂ × Fin M₁ ≃ Fin M₂ × (Fin n → RowClass W) × Fin M₁ :=
          { toFun := fun t => (t.2.1, t.1, t.2.2)
            invFun := fun t => (t.2.1, t.1, t.2.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
      have hs1 : (J.map fun z => (Kn z, z.1.1)).snd = J.map fun z => z.1.1 := by
        refine probDist_eq_of_toVec ?_; funext m
        simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (Kn z)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
      have hs2 : (J.map fun z => (Kn z, z.1.2, z.1.1)).snd = J.map fun z => (z.1.2, z.1.1) := by
        refine probDist_eq_of_toVec ?_; funext p
        simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (Kn z)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
      rw [e1, hs2] at hce_nn
      rw [hs1]
      linarith
    exact h1.trans h2
  -- Part (d2): H(K^n | Y₁^n) ≤ H(K^n | M₁) + H(M₁ | Y₁^n) ≤ H(K^n | M₁) + n εn
  have hpart_d2 : condEntropy (J.map fun z => (Kn z, Y1 z)) ≤
      condEntropy (J.map fun z => (Kn z, z.1.1)) + (n : ℝ) * εn := by
    have h1 : shannonEntropy (J.map fun z => (Kn z, Y1 z)) ≤
        shannonEntropy (J.map fun z => (Kn z, z.1.1, Y1 z)) := by
      have hmap : J.map (fun z => (Kn z, Y1 z)) =
          (J.map fun z => (Kn z, z.1.1, Y1 z)).map (fun t => (t.1, t.2.2)) := by
        rw [map_comp_eq]; rfl
      rw [hmap]; exact shannonEntropy_map_le _ _
    have h2 : 0 ≤ condMutualInfo (J.map fun z => (Kn z, Y1 z, z.1.1)) :=
      condMutualInfo_nonneg _
    unfold condMutualInfo at h2
    unfold condEntropy at hfano ⊢
    simp only [map_comp_eq, Function.comp_def] at h2 hfano ⊢
    have e1 : shannonEntropy (J.map fun z => (Kn z, z.1.1, Y1 z)) =
        shannonEntropy (J.map fun z => (Kn z, Y1 z, z.1.1)) := by
      let e : (Fin n → RowClass W) × Fin M₁ × (Fin n → Y₁) ≃
          (Fin n → RowClass W) × (Fin n → Y₁) × Fin M₁ :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e2 : shannonEntropy (J.map fun z => (Y1 z, z.1.1)) =
        shannonEntropy (J.map fun z => (z.1.1, Y1 z)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    have hs1 : (J.map fun z => (Kn z, Y1 z)).snd = J.map fun z => Y1 z := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (Kn z)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
    have hs2 : (J.map fun z => (Kn z, z.1.1)).snd = J.map fun z => z.1.1 := by
      refine probDist_eq_of_toVec ?_; funext m
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (Kn z)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
    have hs3 : (J.map fun z => (z.1.1, Y1 z)).snd = J.map fun z => Y1 z := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.1.1]; simp; intro m _ hm; simp [Ne.symm hm]; simp
    rw [e1] at h1
    rw [e2] at h2
    rw [hs3] at hfano
    rw [hs1, hs2]
    linarith
  exact ⟨hnonneg, hpart_a, hpart_b, hpart_d1, hpart_d2⟩

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
