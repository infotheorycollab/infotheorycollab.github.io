import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.DivBoundMain

/-!
# Output Mean Ergodicity of Extremal Stationary Processes

This module proves that any extreme point `P` of `stationarySet` is **output mean-ergodic**:
for every block length `m ≥ 1` and output word `w : Fin m → Bool`, letting `μ = (P.outDist m).pmf w`
and `empFreq m w T y = (1/T) ∑_{t=0}^{T-1} 1[y[t..t+m-1] = w]`, we have
`E_{Y ~ P.outDist (T + m)}[(empFreq m w T Y - μ)^2] → 0` as `T → ∞`.

The proof is completely elementary (zero measure theory / Birkhoff theorem):
1. Trapdoor coin-mixing (`stateAt_last_eq_of_exists_false`) bounds the conditional variance
   `E_C[(empFreq - condEmpFreq)^2] ≤ (2(m + b) + 1)/T + 2^{-b}` and shows `phiFreq` (with initial
   ball fixed to `false`) is within `2/T` of `condEmpFreq` and `3/T`-shift-invariant.
2. Stationarity + the parallelogram law on Cesàro averages shows `v_T := E[(empFreq_T - μ)^2] → L`
   and `E[(empFreq_{T₁} - empFreq_{T₂})^2] ≤ 2(v_{T₁} - L) + 2(v_{T₂} - L)`.
3. Tilting `P` by `phiFreq_T / μ_T` produces approximate stationary processes `q_T, r_T` with
   `μ_T q_T + (1 - μ_T) r_T = P.toSpace`. Tychonoff compactness + extremality of `P.toSpace`
   forces every cluster point `q` to equal `P.toSpace`, driving `Cov(phiFreq_{T₁}, phiFreq_{T₂}) → 0`
   and forcing `L = 0`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Set Filter Topology

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

private lemma continuous_finset_sum_me {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Empirical Frequency and Conditional Expectations -/

/-- Empirical frequency of word `w : Fin m → Bool` in a length-`T + m` output string `y`. -/
noncomputable def empFreq (m : ℕ) (w : Fin m → Bool) (T : ℕ) (y : Fin (T + m) → Bool) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, if vecSlice y t.1 (by omega : t.1 + m ≤ T + m) = w then (1 : ℝ) else 0

/-- Conditional probability that the output slice `[t, t + m)` equals `w`, given `(s, x)`. -/
noncomputable def condWordProb (s : Bool) {M : ℕ} (x : Fin M → Bool)
    (m : ℕ) (w : Fin m → Bool) (t : ℕ) (ht : t + m ≤ M) : ℝ :=
  ∑ c : Fin M → Bool, (coinDist M).pmf c *
    if vecSlice (trapdoorOut s x c) t ht = w then (1 : ℝ) else 0

/-- Conditional expectation `E_C[empFreq m w T (trapdoorOut s x C)]` given `(s, x)`. -/
noncomputable def condEmpFreq (s : Bool) (m : ℕ) (w : Fin m → Bool) (T : ℕ)
    (x : Fin (T + m) → Bool) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, condWordProb s x m w t.1 (by omega)

/-- Input-only approximation `φ_T(x) = condEmpFreq false m w T x`. -/
noncomputable def phiFreq (m : ℕ) (w : Fin m → Bool) (T : ℕ) (x : Fin (T + m) → Bool) : ℝ :=
  condEmpFreq false m w T x

lemma empFreq_nonneg (m : ℕ) (w : Fin m → Bool) (T : ℕ) (y : Fin (T + m) → Bool) :
    0 ≤ empFreq m w T y := by
  unfold empFreq
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

lemma empFreq_le_one (m : ℕ) (w : Fin m → Bool) {T : ℕ} (hT : 1 ≤ T) (y : Fin (T + m) → Bool) :
    empFreq m w T y ≤ 1 := by
  unfold empFreq
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  calc (1 / (T : ℝ)) * ∑ t : Fin T, (if vecSlice y t.1 (by omega) = w then (1 : ℝ) else 0)
      ≤ (1 / (T : ℝ)) * ∑ _t : Fin T, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num) (by positivity)
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [ne_of_gt hT_pos]

lemma condEmpFreq_eq_avg (s : Bool) (m : ℕ) (w : Fin m → Bool) (T : ℕ) (x : Fin (T + m) → Bool) :
    condEmpFreq s m w T x =
      ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * empFreq m w T (trapdoorOut s x c) := by
  unfold condEmpFreq condWordProb empFreq
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

lemma condEmpFreq_nonneg (s : Bool) (m : ℕ) (w : Fin m → Bool) (T : ℕ) (x : Fin (T + m) → Bool) :
    0 ≤ condEmpFreq s m w T x := by
  rw [condEmpFreq_eq_avg]
  exact Finset.sum_nonneg fun c _ => mul_nonneg ((coinDist _).nonneg c) (empFreq_nonneg m w T _)

lemma condEmpFreq_le_one (s : Bool) (m : ℕ) (w : Fin m → Bool) {T : ℕ} (hT : 1 ≤ T)
    (x : Fin (T + m) → Bool) : condEmpFreq s m w T x ≤ 1 := by
  rw [condEmpFreq_eq_avg]
  calc ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * empFreq m w T (trapdoorOut s x c)
      ≤ ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * 1 :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (empFreq_le_one m w hT _) ((coinDist _).nonneg c)
    _ = 1 := by simp [(coinDist _).sum_one]

lemma phiFreq_nonneg (m : ℕ) (w : Fin m → Bool) (T : ℕ) (x : Fin (T + m) → Bool) :
    0 ≤ phiFreq m w T x := condEmpFreq_nonneg false m w T x

lemma phiFreq_le_one (m : ℕ) (w : Fin m → Bool) {T : ℕ} (hT : 1 ≤ T) (x : Fin (T + m) → Bool) :
    phiFreq m w T x ≤ 1 := condEmpFreq_le_one false m w hT x

/-! ### 2. Coin-Mixing Bounds via `stateAt_last_eq_of_exists_false` -/

/-- For any two initial balls `s₁, s₂` and any time `t` with `t + m ≤ M`,
`|condWordProb s₁ x m w t ht - condWordProb s₂ x m w t ht| ≤ (1/2)^t`. -/
lemma condWordProb_indep_state (s₁ s₂ : Bool) {M : ℕ} (x : Fin M → Bool)
    (m : ℕ) (w : Fin m → Bool) (t : ℕ) (ht : t + m ≤ M) :
    |condWordProb s₁ x m w t ht - condWordProb s₂ x m w t ht| ≤ (1 / 2 : ℝ) ^ t := by
  unfold condWordProb
  rw [← Finset.sum_sub_distrib]
  -- Whenever `∃ r : Fin t, c ⟨r.1, _⟩ = false`, the state at time `t` is the same for `s₁` and `s₂`!
  have hagree : ∀ c : Fin M → Bool,
      (∃ r : Fin t, c ⟨r.1, by omega⟩ = false) →
      vecSlice (trapdoorOut s₁ x c) t ht = vecSlice (trapdoorOut s₂ x c) t ht := by
    intro c ⟨r, hr⟩
    rw [trapdoorOut_vecSlice ht, trapdoorOut_vecSlice ht]
    have hst : stateAt s₁ x c ⟨t, by omega⟩ = stateAt s₂ x c ⟨t, by omega⟩ := by
      have hpre : ∀ (s : Bool) (j : Fin (t + 1)),
          stateAt s x c ⟨j.1, by omega⟩ =
            stateAt s (vecPrefix x (by omega : t ≤ M)) (vecPrefix c (by omega : t ≤ M)) j := by
        intro s j; induction j using Fin.induction with
        | zero => rfl
        | succ a iha =>
          have hidx : (⟨a.succ.1, by omega⟩ : Fin (M + 1)) = (⟨a.1, by omega⟩ : Fin M).succ :=
            Fin.ext (by simp [Fin.val_succ])
          rw [hidx, stateAt_succ, stateAt_succ]
          have hcs : (⟨a.1, by omega⟩ : Fin M).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
          rw [hcs, iha]; rfl
      have hst1 := hpre s₁ (Fin.last t)
      have hst2 := hpre s₂ (Fin.last t)
      dsimp only [Fin.val_last] at hst1 hst2
      rw [hst1, hst2]
      exact stateAt_last_eq_of_exists_false s₁ s₂ _ _ ⟨r, hr⟩
    rw [hst]
  calc |∑ c : Fin M → Bool, ((coinDist M).pmf c * (if vecSlice (trapdoorOut s₁ x c) t ht = w then (1 : ℝ) else 0) -
          (coinDist M).pmf c * (if vecSlice (trapdoorOut s₂ x c) t ht = w then (1 : ℝ) else 0))|
      ≤ ∑ c : Fin M → Bool, |(coinDist M).pmf c * (if vecSlice (trapdoorOut s₁ x c) t ht = w then (1 : ℝ) else 0) -
          (coinDist M).pmf c * (if vecSlice (trapdoorOut s₂ x c) t ht = w then (1 : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin M → Bool, if (∀ r : Fin t, c ⟨r.1, by omega⟩ = true) then (coinDist M).pmf c else 0 := by
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases hall : ∀ r : Fin t, c ⟨r.1, by omega⟩ = true
        · rw [if_pos hall]
          have hhc : 0 ≤ (coinDist M).pmf c := (coinDist M).nonneg c
          rw [← mul_sub, abs_mul, abs_of_nonneg hhc]
          have h1 : |(if vecSlice (trapdoorOut s₁ x c) t ht = w then (1 : ℝ) else 0) -
              (if vecSlice (trapdoorOut s₂ x c) t ht = w then (1 : ℝ) else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          nlinarith
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨r, hr⟩ := hall
          have hrf : c ⟨r.1, by omega⟩ = false := by
            cases hc : c ⟨r.1, by omega⟩
            · rfl
            · exact absurd hc hr
          rw [hagree c ⟨r, hrf⟩, sub_self, abs_zero]
    _ = (1 / 2 : ℝ) ^ t := by
        let eC : (Fin M → Bool) ≃ ((Fin t → Bool) × (Fin (M - t) → Bool)) :=
          { toFun := fun c => (vecPrefix c (by omega), vecSlice c t (by omega))
            invFun := fun ⟨c1, c2⟩ i => if h : i.1 < t then c1 ⟨i.1, h⟩ else c2 ⟨i.1 - t, by omega⟩
            left_inv := fun c => funext fun i => by
              by_cases h : i.1 < t
              · change (if h' : i.1 < t then c ⟨i.1, by omega⟩ else _) = c i; rw [dif_pos h]
              · change (if h' : i.1 < t then _ else c ⟨t + (i.1 - t), by omega⟩) = c i
                rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun ⟨c1, c2⟩ => Prod.ext
              (funext fun i => by change (if h : i.1 < t then c1 ⟨i.1, h⟩ else _) = c1 i; rw [dif_pos i.2])
              (funext fun i => by
                have hnot : ¬ (t + i.1 < t) := by omega
                change (if h : t + i.1 < t then _ else c2 ⟨t + i.1 - t, by omega⟩) = c2 i
                rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega) }
        rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        have hcond : ∀ c1 c2,
            (∀ r : Fin t, eC.symm (c1, c2) ⟨r.1, by omega⟩ = true) ↔ c1 = fun _ => true := by
          intro c1 c2; constructor
          · intro h; funext r
            have hr := h r
            change (if h' : r.1 < t then c1 ⟨r.1, h'⟩ else _) = true at hr
            rw [dif_pos r.2] at hr; exact hr
          · intro h r
            change (if h' : r.1 < t then c1 ⟨r.1, h'⟩ else _) = true
            rw [dif_pos r.2, h]
        simp_rw [hcond]
        rw [Finset.sum_eq_single (fun _ : Fin t => true)]
        · simp only [↓reduceIte, coinDist_pmf]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          have hpow : (1 / 2 : ℝ) ^ M = (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ (M - t) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          have h2 : ((2 ^ (M - t) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - t) = 1 := by
            push_cast; rw [← mul_pow]; norm_num
          calc ((2 ^ (M - t) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ (M - t))
              = (1 / 2 : ℝ) ^ t * (((2 ^ (M - t) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - t)) := by ring
            _ = (1 / 2 : ℝ) ^ t := by rw [h2, mul_one]
        · intro c1 _ hne; apply Finset.sum_eq_zero; intro c2 _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Geometric sum bound: `∑ t : Fin T, (1/2)^t ≤ 2`. -/
lemma sum_half_pow_le_two (T : ℕ) : ∑ t : Fin T, (1 / 2 : ℝ) ^ t.1 ≤ 2 := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hgeom : ∑ t : Fin (k + 1), (1 / 2 : ℝ) ^ t.1 = 2 - (1 / 2 : ℝ) ^ k := by
      clear ih
      induction k with
      | zero => simp; norm_num
      | succ m ihm =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.coe_castSucc, Fin.val_last]
        rw [ihm]
        have : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m / 2 := by rw [pow_succ]; ring
        linarith
    rw [hgeom]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]

/-- `|condEmpFreq s m w T x - phiFreq m w T x| ≤ 2 / T`. -/
lemma condEmpFreq_sub_phiFreq_le (s : Bool) (m : ℕ) (w : Fin m → Bool) {T : ℕ} (hT : 1 ≤ T)
    (x : Fin (T + m) → Bool) :
    |condEmpFreq s m w T x - phiFreq m w T x| ≤ 2 / (T : ℝ) := by
  unfold phiFreq condEmpFreq
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))]
  calc (1 / (T : ℝ)) * |∑ t : Fin T, (condWordProb s x m w t.1 (by omega) - condWordProb false x m w t.1 (by omega))|
      ≤ (1 / (T : ℝ)) * ∑ t : Fin T, |condWordProb s x m w t.1 (by omega) - condWordProb false x m w t.1 (by omega)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (T : ℝ)) * ∑ t : Fin T, (1 / 2 : ℝ) ^ t.1 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => condWordProb_indep_state s false x m w t.1 _) (by positivity)
    _ ≤ (1 / (T : ℝ)) * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two T) (by positivity)
    _ = 2 / (T : ℝ) := by ring

/-- One-step decomposition of `condWordProb` at `t + 1`:
averaging over the first coin `c 0` reduces `condWordProb s x m w (t + 1)` to a 2-point average
over `condWordProb s₁ (vecTail x) m w t`. -/
private lemma condWordProb_succ_eq (s : Bool) {M : ℕ} (hM : 1 ≤ M) (x : Fin M → Bool)
    (m : ℕ) (w : Fin m → Bool) (t : ℕ) (ht : t + 1 + m ≤ M) :
    condWordProb s x m w (t + 1) ht =
      (1 / 2 : ℝ) * condWordProb (trapdoorStep s (x ⟨0, by omega⟩) true).2 (vecTail x) m w t (by omega) +
      (1 / 2 : ℝ) * condWordProb (trapdoorStep s (x ⟨0, by omega⟩) false).2 (vecTail x) m w t (by omega) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  unfold condWordProb
  let eC : (Fin (k + 1) → Bool) ≃ (Bool × (Fin k → Bool)) :=
    { toFun := fun c => (c 0, Fin.tail c)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun c => Fin.cons_self_tail c
      right_inv := fun ⟨c0, ct⟩ => by simp }
  rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
  have hslice : ∀ (c0 : Bool) (ct : Fin k → Bool),
      vecSlice (trapdoorOut s x (Fin.cons c0 ct)) (t + 1) ht =
        vecSlice (trapdoorOut (trapdoorStep s (x 0) c0).2 (vecTail x) ct) t (by omega) := by
    intro c0 ct
    have hst : ∀ j : Fin (k + 1),
        stateAt s x (Fin.cons c0 ct) j.succ =
          stateAt (trapdoorStep s (x 0) c0).2 (vecTail x) ct j := by
      intro j; induction j using Fin.induction with
      | zero => rw [stateAt_succ, stateAt_zero]; simp [Fin.cons]
      | succ a iha =>
        rw [stateAt_succ, stateAt_succ]
        have hcs : a.succ.castSucc = a.castSucc.succ := rfl
        rw [hcs, iha]; simp [Fin.cons, vecTail]; rfl
    funext i
    unfold vecSlice trapdoorOut
    have hidx : (⟨t + 1 + i.1, by omega⟩ : Fin (k + 1)) = (⟨t + i.1, by omega⟩ : Fin k).succ :=
      Fin.ext (by simp [Fin.val_succ]; omega)
    rw [hidx]
    have hcs : (⟨t + i.1, by omega⟩ : Fin k).succ.castSucc = (⟨t + i.1, by omega⟩ : Fin k).castSucc.succ := rfl
    rw [hcs, hst]
    simp [Fin.cons, vecTail]
  have hcoin : ∀ (c0 : Bool) (ct : Fin k → Bool),
      (coinDist (k + 1)).pmf (Fin.cons c0 ct) = (1 / 2 : ℝ) * (coinDist k).pmf ct := by
    intro c0 ct; simp [coinDist_pmf, pow_succ']
  simp only [eC, Equiv.coe_fn_symm_mk, hslice, hcoin, Finset.mul_sum]
  have hx0 : x ⟨0, by omega⟩ = x 0 := rfl
  rw [hx0]
  simp only [mul_assoc]; rfl

/-- `condWordProb` only depends on the prefix of `x` up to `t + m`. -/
private lemma condWordProb_prefix_eq (s : Bool) {M₁ M₂ : ℕ} (h12 : M₁ ≤ M₂)
    (x : Fin M₂ → Bool) (m : ℕ) (w : Fin m → Bool) (t : ℕ) (ht : t + m ≤ M₁) :
    condWordProb s (vecPrefix x h12) m w t ht =
      condWordProb s x m w t (by omega) := by
  unfold condWordProb
  let eC : (Fin M₂ → Bool) ≃ ((Fin M₁ → Bool) × (Fin (M₂ - M₁) → Bool)) :=
    { toFun := fun c => (vecPrefix c h12, vecSlice c M₁ (by omega))
      invFun := fun ⟨c1, c2⟩ i => if h : i.1 < M₁ then c1 ⟨i.1, h⟩ else c2 ⟨i.1 - M₁, by omega⟩
      left_inv := fun c => funext fun i => by
        by_cases h : i.1 < M₁
        · change (if h' : i.1 < M₁ then c ⟨i.1, by omega⟩ else _) = c i; rw [dif_pos h]
        · change (if h' : i.1 < M₁ then _ else c ⟨M₁ + (i.1 - M₁), by omega⟩) = c i
          rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨c1, c2⟩ => Prod.ext
        (funext fun i => by change (if h : i.1 < M₁ then c1 ⟨i.1, h⟩ else _) = c1 i; rw [dif_pos i.2])
        (funext fun i => by
          have hnot : ¬ (M₁ + i.1 < M₁) := by omega
          change (if h : M₁ + i.1 < M₁ then _ else c2 ⟨M₁ + i.1 - M₁, by omega⟩) = c2 i
          rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega) }
  symm
  rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  have hout : ∀ c2 : Fin (M₂ - M₁) → Bool,
      vecSlice (trapdoorOut s x (eC.symm (c1, c2))) t (by omega) =
        vecSlice (trapdoorOut s (vecPrefix x h12) c1) t ht := by
    intro c2
    have hst : ∀ j : Fin (M₁ + 1),
        stateAt s x (eC.symm (c1, c2)) ⟨j.1, by omega⟩ = stateAt s (vecPrefix x h12) c1 j := by
      intro j; induction j using Fin.induction with
      | zero => rfl
      | succ a iha =>
        have hidx : (⟨a.succ.1, by omega⟩ : Fin (M₂ + 1)) = (⟨a.1, by omega⟩ : Fin M₂).succ :=
          Fin.ext (by simp [Fin.val_succ])
        rw [hidx, stateAt_succ, stateAt_succ]
        have hcs : (⟨a.1, by omega⟩ : Fin M₂).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
        rw [hcs, iha]
        have hc : eC.symm (c1, c2) ⟨a.1, by omega⟩ = c1 a := by
          change (if h : a.1 < M₁ then c1 ⟨a.1, h⟩ else _) = c1 a; rw [dif_pos a.2]
        rw [hc]; rfl
    funext i
    unfold vecSlice trapdoorOut
    have hcs : (⟨t + i.1, by omega⟩ : Fin M₂).castSucc = ⟨(⟨t + i.1, by omega⟩ : Fin M₁).castSucc.1, by omega⟩ := rfl
    rw [hcs, hst]
    have hc : eC.symm (c1, c2) ⟨t + i.1, by omega⟩ = c1 ⟨t + i.1, by omega⟩ := by
      change (if h : t + i.1 < M₁ then c1 ⟨t + i.1, h⟩ else _) = c1 ⟨t + i.1, by omega⟩
      rw [dif_pos (by omega)]
    rw [hc]; rfl
  simp_rw [hout]
  have hcoin : ∀ c2 : Fin (M₂ - M₁) → Bool,
      (coinDist M₂).pmf (eC.symm (c1, c2)) = (coinDist M₁).pmf c1 * (coinDist (M₂ - M₁)).pmf c2 := by
    intro c2; simp only [coinDist_pmf, ← pow_add]; congr 1; omega
  simp_rw [hcoin]
  trans (∑ c2 : Fin (M₂ - M₁) → Bool, (coinDist (M₂ - M₁)).pmf c2 *
      ((coinDist M₁).pmf c1 * if vecSlice (trapdoorOut s (vecPrefix x h12) c1) t ht = w then (1 : ℝ) else 0))
  · exact Finset.sum_congr rfl fun c2 _ => by ring
  · rw [← Finset.sum_mul, (coinDist (M₂ - M₁)).sum_one, one_mul]

/-- Shift invariance of `phiFreq`:
`|phiFreq m w T (vecInit x) - phiFreq m w T (vecTail x)| ≤ 3 / T`. -/
lemma phiFreq_shift_le (m : ℕ) (w : Fin m → Bool) {T : ℕ} (hT : 1 ≤ T)
    (x : Fin (T + m + 1) → Bool) :
    |phiFreq m w T (vecPrefix x (Nat.le_succ (T + m))) -
      phiFreq m w T (vecTail x)| ≤ 3 / (T : ℝ) := by
  unfold phiFreq condEmpFreq
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))]
  -- Split `∑_{t=0}^{T-1}` on LHS into `t = 0` plus `t = 1..T-1`, and on RHS into `t = 0..T-2` plus `t = T-1`!
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero]
  have hmid : (∑ i : Fin k, condWordProb false (vecPrefix x (Nat.le_succ (k + 1 + m))) m w i.succ.1 (by omega)) -
      (∑ i : Fin k, condWordProb false (vecTail x) m w i.castSucc.1 (by omega)) =
      ∑ i : Fin k, (condWordProb false x m w (i.1 + 1) (by omega) -
        condWordProb false (vecTail x) m w i.1 (by omega)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [condWordProb_prefix_eq false (Nat.le_succ (k + 1 + m)) x m w i.succ.1 (by omega)]
    rfl
  have hrew : (condWordProb false (vecPrefix x (Nat.le_succ (k + 1 + m))) m w 0 (by omega) +
        ∑ i : Fin k, condWordProb false (vecPrefix x (Nat.le_succ (k + 1 + m))) m w i.succ.1 (by omega)) -
      ((∑ i : Fin k, condWordProb false (vecTail x) m w i.castSucc.1 (by omega)) +
        condWordProb false (vecTail x) m w (Fin.last k).1 (by omega)) =
      (condWordProb false (vecPrefix x (Nat.le_succ (k + 1 + m))) m w 0 (by omega) -
        condWordProb false (vecTail x) m w (Fin.last k).1 (by omega)) +
      ∑ i : Fin k, (condWordProb false x m w (i.1 + 1) (by omega) -
        condWordProb false (vecTail x) m w i.1 (by omega)) := by
    linarith [hmid]
  rw [hrew]
  have hcw_bounds : ∀ (s : Bool) {M : ℕ} (z : Fin M → Bool) (t : ℕ) (ht : t + m ≤ M),
      0 ≤ condWordProb s z m w t ht ∧ condWordProb s z m w t ht ≤ 1 := by
    intro s M z t ht; unfold condWordProb
    constructor
    · exact Finset.sum_nonneg fun c _ => mul_nonneg ((coinDist M).nonneg c) (by split_ifs <;> norm_num)
    · calc ∑ c : Fin M → Bool, (coinDist M).pmf c * (if vecSlice (trapdoorOut s z c) t ht = w then (1 : ℝ) else 0)
          ≤ ∑ c : Fin M → Bool, (coinDist M).pmf c * 1 :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ((coinDist M).nonneg c)
        _ = 1 := by simp [(coinDist M).sum_one]
  have hb0 : |condWordProb false (vecPrefix x (Nat.le_succ (k + 1 + m))) m w 0 (by omega) -
      condWordProb false (vecTail x) m w (Fin.last k).1 (by omega)| ≤ 1 := by
    have h1 := hcw_bounds false (vecPrefix x (Nat.le_succ (k + 1 + m))) 0 (by omega)
    have h2 := hcw_bounds false (vecTail x) (Fin.last k).1 (by omega)
    rw [abs_le]; constructor <;> linarith
  have hstep : ∀ i : Fin k,
      |condWordProb false x m w (i.1 + 1) (by omega) - condWordProb false (vecTail x) m w i.1 (by omega)| ≤
        (1 / 2 : ℝ) ^ i.1 := by
    intro i
    rw [condWordProb_succ_eq false (by omega) x m w i.1 (by omega)]
    set sT := (trapdoorStep false (x ⟨0, by omega⟩) true).2
    set sF := (trapdoorStep false (x ⟨0, by omega⟩) false).2
    have heq : (1 / 2 : ℝ) * condWordProb sT (vecTail x) m w i.1 (by omega) +
        (1 / 2 : ℝ) * condWordProb sF (vecTail x) m w i.1 (by omega) -
        condWordProb false (vecTail x) m w i.1 (by omega) =
        (1 / 2 : ℝ) * (condWordProb sT (vecTail x) m w i.1 (by omega) - condWordProb false (vecTail x) m w i.1 (by omega)) +
        (1 / 2 : ℝ) * (condWordProb sF (vecTail x) m w i.1 (by omega) - condWordProb false (vecTail x) m w i.1 (by omega)) := by
      ring
    rw [heq]
    set dT := condWordProb sT (vecTail x) m w i.1 (by omega) - condWordProb false (vecTail x) m w i.1 (by omega)
    set dF := condWordProb sF (vecTail x) m w i.1 (by omega) - condWordProb false (vecTail x) m w i.1 (by omega)
    have h1 : |dT| ≤ (1 / 2 : ℝ) ^ i.1 := condWordProb_indep_state sT false (vecTail x) m w i.1 (by omega)
    have h2 : |dF| ≤ (1 / 2 : ℝ) ^ i.1 := condWordProb_indep_state sF false (vecTail x) m w i.1 (by omega)
    calc |(1 / 2 : ℝ) * dT + (1 / 2 : ℝ) * dF|
        ≤ |(1 / 2 : ℝ) * dT| + |(1 / 2 : ℝ) * dF| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |dT| + (1 / 2 : ℝ) * |dF| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i.1 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i.1 := by linarith
      _ = (1 / 2 : ℝ) ^ i.1 := by ring
  calc (1 / ((k + 1 : ℕ) : ℝ)) * |_|
      ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (1 + ∑ i : Fin k, (1 / 2 : ℝ) ^ i.1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_step : ∑ i : Fin k, |condWordProb false x m w (i.1 + 1) (by omega) -
            condWordProb false (vecTail x) m w i.1 (by omega)| ≤ ∑ i : Fin k, (1 / 2 : ℝ) ^ i.1 :=
          Finset.sum_le_sum fun i _ => hstep i
        calc |_| ≤ |_| + |∑ i : Fin k, _| := abs_add_le _ _
          _ ≤ 1 + ∑ i : Fin k, |_| := add_le_add hb0 (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ 1 + ∑ i : Fin k, (1 / 2 : ℝ) ^ i.1 := by linarith
    _ ≤ (1 / ((k + 1 : ℕ) : ℝ)) * 3 := by
        refine mul_le_mul_of_nonneg_left (by linarith [sum_half_pow_le_two k]) (by positivity)
    _ = 3 / ((k + 1 : ℕ) : ℝ) := by ring

/-- Conditional variance of `empFreq m w T (trapdoorOut s x C)` given `(s, x)`:
`E_C[(empFreq - condEmpFreq)^2] ≤ (2(m + b) + 1)/T + (1/2)^b`. -/
lemma empFreq_cond_var_le (s : Bool) (m : ℕ) (w : Fin m → Bool) {T b : ℕ} (hT : 1 ≤ T)
    (x : Fin (T + m) → Bool) :
    ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c *
      (empFreq m w T (trapdoorOut s x c) - condEmpFreq s m w T x) ^ 2 ≤
      (2 * ((m + b : ℕ) : ℝ) + 1) / (T : ℝ) + (1 / 2 : ℝ) ^ b := by
  let Z : Fin T → (Fin (T + m) → Bool) → ℝ :=
    fun t c => if vecSlice (trapdoorOut s x c) t.1 (by omega) = w then 1 else 0
  let μ : Fin T → ℝ := fun t => condWordProb s x m w t.1 (by omega)
  have hcov : ∀ i j : Fin T,
      |∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * ((Z i c - μ i) * (Z j c - μ j))| ≤
        if i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1 then (1 / 2 : ℝ) ^ b else 1 := by
    -- Helper for the ordered case `i.1 + m + b ≤ j.1`!
    have hord : ∀ i j : Fin T, i.1 + m + b ≤ j.1 →
        |∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * ((Z i c - μ i) * (Z j c - μ j))| ≤
          (1 / 2 : ℝ) ^ b := by
      intro i j hij
      set k := i.1 + m with hk_def
      have hk : k ≤ T + m := by omega
      let eC : (Fin (T + m) → Bool) ≃ ((Fin k → Bool) × (Fin (T + m - k) → Bool)) :=
        { toFun := fun c => (vecPrefix c hk, vecSlice c k (by omega))
          invFun := fun ⟨c1, c2⟩ idx => if h : idx.1 < k then c1 ⟨idx.1, h⟩ else c2 ⟨idx.1 - k, by omega⟩
          left_inv := fun c => funext fun idx => by
            by_cases h : idx.1 < k
            · change (if h' : idx.1 < k then c ⟨idx.1, by omega⟩ else _) = c idx; rw [dif_pos h]
            · change (if h' : idx.1 < k then _ else c ⟨k + (idx.1 - k), by omega⟩) = c idx
              rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨c1, c2⟩ => Prod.ext
            (funext fun idx => by change (if h : idx.1 < k then c1 ⟨idx.1, h⟩ else _) = c1 idx; rw [dif_pos idx.2])
            (funext fun idx => by
              have hnot : ¬ (k + idx.1 < k) := by omega
              change (if h : k + idx.1 < k then _ else c2 ⟨k + idx.1 - k, by omega⟩) = c2 idx
              rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega) }
      -- `Z i (eC.symm (c1, c2))` depends ONLY on `c1`!
      have hZi : ∀ c1 c2, Z i (eC.symm (c1, c2)) =
          if vecSlice (trapdoorOut s (vecPrefix x hk) c1) i.1 (by omega) = w then 1 else 0 := by
        intro c1 c2
        have hst : ∀ r : Fin (k + 1),
            stateAt s x (eC.symm (c1, c2)) ⟨r.1, by omega⟩ = stateAt s (vecPrefix x hk) c1 r := by
          intro r; induction r using Fin.induction with
          | zero => rfl
          | succ a iha =>
            have hidx : (⟨a.succ.1, by omega⟩ : Fin (T + m + 1)) = (⟨a.1, by omega⟩ : Fin (T + m)).succ :=
              Fin.ext (by simp [Fin.val_succ])
            rw [hidx, stateAt_succ, stateAt_succ]
            have hcs : (⟨a.1, by omega⟩ : Fin (T + m)).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
            rw [hcs, iha]
            have hc : eC.symm (c1, c2) ⟨a.1, by omega⟩ = c1 a := by
              change (if h : a.1 < k then c1 ⟨a.1, h⟩ else _) = c1 a; rw [dif_pos a.2]
            rw [hc]; rfl
        have hvs : vecSlice (trapdoorOut s x (eC.symm (c1, c2))) i.1 (by omega) =
            vecSlice (trapdoorOut s (vecPrefix x hk) c1) i.1 (by omega) := by
          funext r; unfold vecSlice trapdoorOut
          have hcs : (⟨i.1 + r.1, by omega⟩ : Fin (T + m)).castSucc =
              ⟨(⟨i.1 + r.1, by omega⟩ : Fin k).castSucc.1, by omega⟩ := rfl
          rw [hcs, hst]
          have hc : eC.symm (c1, c2) ⟨i.1 + r.1, by omega⟩ = c1 ⟨i.1 + r.1, by omega⟩ := by
            change (if h : i.1 + r.1 < k then c1 ⟨i.1 + r.1, h⟩ else _) = c1 ⟨i.1 + r.1, by omega⟩
            rw [dif_pos (by omega)]
          rw [hc]; rfl
        simp [Z, hvs]
      -- And `E_{c2}[Z j (eC.symm (c1, c2))] = condWordProb (stateAt s (vecPrefix x hk) c1 (Fin.last k)) (vecSlice x k _) m w (j - k) _`!
      have hZj_exp : ∀ c1,
          (∑ c2 : Fin (T + m - k) → Bool, (coinDist (T + m - k)).pmf c2 * Z j (eC.symm (c1, c2))) =
          condWordProb (stateAt s (vecPrefix x hk) c1 (Fin.last k))
            (vecSlice x k (by omega : k + (T + m - k) ≤ T + m)) m w (j.1 - k) (by omega) := by
        intro c1
        unfold condWordProb
        refine Finset.sum_congr rfl fun c2 _ => ?_
        congr 1
        have hst_k : stateAt s x (eC.symm (c1, c2)) ⟨k, by omega⟩ = stateAt s (vecPrefix x hk) c1 (Fin.last k) := by
          have hst : ∀ r : Fin (k + 1),
              stateAt s x (eC.symm (c1, c2)) ⟨r.1, by omega⟩ = stateAt s (vecPrefix x hk) c1 r := by
            intro r; induction r using Fin.induction with
            | zero => rfl
            | succ a iha =>
              have hidx : (⟨a.succ.1, by omega⟩ : Fin (T + m + 1)) = (⟨a.1, by omega⟩ : Fin (T + m)).succ :=
                Fin.ext (by simp [Fin.val_succ])
              rw [hidx, stateAt_succ, stateAt_succ]
              have hcs : (⟨a.1, by omega⟩ : Fin (T + m)).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
              rw [hcs, iha]
              have hc : eC.symm (c1, c2) ⟨a.1, by omega⟩ = c1 a := by
                change (if h : a.1 < k then c1 ⟨a.1, h⟩ else _) = c1 a; rw [dif_pos a.2]
              rw [hc]; rfl
          exact hst (Fin.last k)
        have hc2 : vecSlice (eC.symm (c1, c2)) k (by omega : k + (T + m - k) ≤ T + m) = c2 :=
          congrArg Prod.snd (eC.right_inv (c1, c2))
        have hvs := trapdoorOut_vecSlice (by omega : k + (T + m - k) ≤ T + m) s x (eC.symm (c1, c2))
        rw [hst_k, hc2] at hvs
        have hj2 := j.2
        have hslice_j : vecSlice (k := m) (trapdoorOut s x (eC.symm (c1, c2))) j.1 (by omega) =
            vecSlice (k := m) (trapdoorOut (stateAt s (vecPrefix x hk) c1 (Fin.last k))
              (vecSlice x k (by omega)) c2) (j.1 - k) (by omega) := by
          funext r
          have hr2 := r.2; have hi2 := i.2
          have := congrFun hvs ⟨j.1 - k + r.1, by omega⟩
          unfold vecSlice at this ⊢
          have hidx : (⟨k + (j.1 - k + r.1), by omega⟩ : Fin (T + m)) = ⟨j.1 + r.1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx] at this; exact this
        simp [Z, hslice_j]
      -- Also `μ j = E_{c1}[condWordProb (stateAt ... c1) ...]` and `E_{c1}[Z i - μ i] = 0`!
      set f_i : (Fin k → Bool) → ℝ := fun c1 =>
        (if vecSlice (trapdoorOut s (vecPrefix x hk) c1) i.1 (by omega) = w then 1 else 0) - μ i
      set g_j : (Fin k → Bool) → ℝ := fun c1 =>
        condWordProb (stateAt s (vecPrefix x hk) c1 (Fin.last k))
          (vecSlice x k (by omega : k + (T + m - k) ≤ T + m)) m w (j.1 - k) (by omega)
      set g_j0 : ℝ := condWordProb false (vecSlice x k (by omega : k + (T + m - k) ≤ T + m)) m w (j.1 - k) (by omega)
      have hcoin : ∀ c1 c2, (coinDist (T + m)).pmf (eC.symm (c1, c2)) =
          (coinDist k).pmf c1 * (coinDist (T + m - k)).pmf c2 := by
        intro c1 c2; simp only [coinDist_pmf, ← pow_add]; congr 1; omega
      have hsum_fi : ∑ c1 : Fin k → Bool, (coinDist k).pmf c1 * f_i c1 = 0 := by
        have h1 : (∑ c1 : Fin k → Bool, (coinDist k).pmf c1 *
            (if vecSlice (trapdoorOut s (vecPrefix x hk) c1) i.1 (by omega) = w then (1 : ℝ) else 0)) = μ i :=
          condWordProb_prefix_eq s hk x m w i.1 (by omega)
        simp only [f_i, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (coinDist k).sum_one, one_mul]
        linarith
      have hrewrite : (∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * ((Z i c - μ i) * (Z j c - μ j))) =
          ∑ c1 : Fin k → Bool, (coinDist k).pmf c1 * (f_i c1 * (g_j c1 - g_j0)) := by
        rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        have h1 : ∀ c1 : Fin k → Bool,
            (∑ c2 : Fin (T + m - k) → Bool, (coinDist (T + m)).pmf (eC.symm (c1, c2)) *
              ((Z i (eC.symm (c1, c2)) - μ i) * (Z j (eC.symm (c1, c2)) - μ j))) =
            (coinDist k).pmf c1 * (f_i c1 * (g_j c1 - μ j)) := by
          intro c1
          simp_rw [hcoin, hZi]
          have h2 : (∑ c2 : Fin (T + m - k) → Bool, (coinDist k).pmf c1 * (coinDist (T + m - k)).pmf c2 *
              (f_i c1 * (Z j (eC.symm (c1, c2)) - μ j))) =
              (coinDist k).pmf c1 * (f_i c1 *
                (∑ c2 : Fin (T + m - k) → Bool, (coinDist (T + m - k)).pmf c2 * (Z j (eC.symm (c1, c2)) - μ j))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun c2 _ => by ring
          rw [h2]
          congr 2
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (coinDist _).sum_one, one_mul]
          rw [hZj_exp c1]
        simp_rw [h1]
        have hshift : (∑ c1 : Fin k → Bool, (coinDist k).pmf c1 * (f_i c1 * (g_j c1 - μ j))) -
            (∑ c1 : Fin k → Bool, (coinDist k).pmf c1 * (f_i c1 * (g_j c1 - g_j0))) =
            (g_j0 - μ j) * (∑ c1 : Fin k → Bool, (coinDist k).pmf c1 * f_i c1) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c1 _ => by ring
        rw [hsum_fi, mul_zero] at hshift; linarith
      rw [hrewrite]
      calc |∑ c1 : Fin k → Bool, (coinDist k).pmf c1 * (f_i c1 * (g_j c1 - g_j0))|
          ≤ ∑ c1 : Fin k → Bool, |(coinDist k).pmf c1 * (f_i c1 * (g_j c1 - g_j0))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c1 : Fin k → Bool, (coinDist k).pmf c1 * (1 / 2 : ℝ) ^ b := by
            refine Finset.sum_le_sum fun c1 _ => ?_
            rw [abs_mul, abs_of_nonneg ((coinDist k).nonneg c1), abs_mul]
            have hfi : |f_i c1| ≤ 1 := by
              have hμ_ge : 0 ≤ μ i := Finset.sum_nonneg fun c _ =>
                mul_nonneg ((coinDist _).nonneg c) (by split_ifs <;> norm_num)
              have hμ_le : μ i ≤ 1 := by
                calc μ i ≤ ∑ c, (coinDist (T + m)).pmf c * 1 :=
                      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ((coinDist _).nonneg c)
                  _ = 1 := by simp [(coinDist _).sum_one]
              unfold f_i; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
            have hgj : |g_j c1 - g_j0| ≤ (1 / 2 : ℝ) ^ b := by
              calc |g_j c1 - g_j0| ≤ (1 / 2 : ℝ) ^ (j.1 - k) :=
                    condWordProb_indep_state _ false _ m w (j.1 - k) (by omega)
                _ ≤ (1 / 2 : ℝ) ^ b := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hmul : |f_i c1| * |g_j c1 - g_j0| ≤ 1 * (1 / 2 : ℝ) ^ b :=
              mul_le_mul hfi hgj (abs_nonneg _) zero_le_one
            rw [one_mul] at hmul
            exact mul_le_mul_of_nonneg_left hmul ((coinDist k).nonneg c1)
        _ = (1 / 2 : ℝ) ^ b := by rw [← Finset.sum_mul, (coinDist k).sum_one, one_mul]
    intro i j
    by_cases h : i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1
    · rw [if_pos h]
      rcases h with hij | hji
      · exact hord i j hij
      · have hsymm : (∑ c, (coinDist (T + m)).pmf c * ((Z i c - μ i) * (Z j c - μ j))) =
            ∑ c, (coinDist (T + m)).pmf c * ((Z j c - μ j) * (Z i c - μ i)) :=
          Finset.sum_congr rfl fun c _ => by ring
        rw [hsymm]; exact hord j i hji
    · rw [if_neg h]
      calc |∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * ((Z i c - μ i) * (Z j c - μ j))|
          ≤ ∑ c : Fin (T + m) → Bool, |(coinDist (T + m)).pmf c * ((Z i c - μ i) * (Z j c - μ j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * 1 := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [abs_mul, abs_of_nonneg ((coinDist _).nonneg c), abs_mul]
            have hbound : ∀ t : Fin T, |Z t c - μ t| ≤ 1 := fun t => by
              have hμ_ge : 0 ≤ μ t := Finset.sum_nonneg fun c' _ =>
                mul_nonneg ((coinDist _).nonneg c') (by split_ifs <;> norm_num)
              have hμ_le : μ t ≤ 1 := by
                calc μ t ≤ ∑ c', (coinDist (T + m)).pmf c' * 1 :=
                      Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ((coinDist _).nonneg c')
                  _ = 1 := by simp [(coinDist _).sum_one]
              unfold Z; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
            exact mul_le_mul_of_nonneg_left
              (by simpa using mul_le_mul (hbound i) (hbound j) (abs_nonneg _) zero_le_one) ((coinDist _).nonneg c)
        _ = 1 := by simp [(coinDist _).sum_one]
  -- Expand `E_C[(empFreq - condEmpFreq)^2] = (1/T^2) ∑_{i, j} Cov(Z_i, Z_j)`!
  have hexp : (∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c *
        (empFreq m w T (trapdoorOut s x c) - condEmpFreq s m w T x) ^ 2) =
      (1 / ((T : ℝ) ^ 2)) * ∑ i : Fin T, ∑ j : Fin T,
        ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * ((Z i c - μ i) * (Z j c - μ j)) := by
    have hsq : ∀ c : Fin (T + m) → Bool,
        (empFreq m w T (trapdoorOut s x c) - condEmpFreq s m w T x) ^ 2 =
        (1 / ((T : ℝ) ^ 2)) * ∑ i : Fin T, ∑ j : Fin T, (Z i c - μ i) * (Z j c - μ j) := by
      intro c
      have hdiff : empFreq m w T (trapdoorOut s x c) - condEmpFreq s m w T x =
          (1 / (T : ℝ)) * ∑ i : Fin T, (Z i c - μ i) := by
        unfold empFreq condEmpFreq; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, mul_pow, one_div_pow, sq (∑ i : Fin T, (Z i c - μ i)), Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hexp]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  -- For each `i : Fin T`, count `j` with `¬ (i + m + b ≤ j ∨ j + m + b ≤ i)`: at most `2 * (m + b) + 1`!
  have hrow : ∀ i : Fin T,
      ∑ j : Fin T, (if i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1 then (1 / 2 : ℝ) ^ b else 1) ≤
        (2 * ((m + b : ℕ) : ℝ) + 1) + (T : ℝ) * (1 / 2 : ℝ) ^ b := by
    intro i
    have hle : ∑ j : Fin T, (if i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1 then (1 / 2 : ℝ) ^ b else 1) ≤
        (∑ j : Fin T, if ¬ (i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1) then (1 : ℝ) else 0) +
        (∑ _j : Fin T, (1 / 2 : ℝ) ^ b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs <;> linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b by positivity]
    have hcard_close : (Finset.univ.filter fun j : Fin T => ¬ (i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1)).card ≤
        2 * (m + b) + 1 := by
      have hsub : (Finset.univ.filter fun j : Fin T => ¬ (i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1)).image Fin.val ⊆
          Finset.Icc (i.1 - (m + b)) (i.1 + (m + b)) := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        have hj' := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_Icc]; omega
      calc (Finset.univ.filter fun j : Fin T => ¬ (i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1)).card
          = ((Finset.univ.filter fun j : Fin T => ¬ (i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc (i.1 - (m + b)) (i.1 + (m + b))).card := Finset.card_le_card hsub
        _ = i.1 + (m + b) + 1 - (i.1 - (m + b)) := Nat.card_Icc _ _
        _ ≤ 2 * (m + b) + 1 := by omega
    have hsum1 : (∑ j : Fin T, if ¬ (i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1) then (1 : ℝ) else 0) ≤
        2 * ((m + b : ℕ) : ℝ) + 1 := by
      rw [Finset.sum_boole]
      exact_mod_cast hcard_close
    have hsum2 : (∑ _j : Fin T, (1 / 2 : ℝ) ^ b) = (T : ℝ) * (1 / 2 : ℝ) ^ b := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  calc (1 / (T : ℝ) ^ 2) * ∑ i : Fin T, ∑ j : Fin T,
          ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * ((Z i c - μ i) * (Z j c - μ j))
      ≤ (1 / (T : ℝ) ^ 2) * ∑ i : Fin T, ∑ j : Fin T,
          (if i.1 + m + b ≤ j.1 ∨ j.1 + m + b ≤ i.1 then (1 / 2 : ℝ) ^ b else 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_trans (le_abs_self _) (hcov i j)
    _ ≤ (1 / (T : ℝ) ^ 2) * ∑ _i : Fin T, ((2 * ((m + b : ℕ) : ℝ) + 1) + (T : ℝ) * (1 / 2 : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (by positivity)
    _ = (2 * ((m + b : ℕ) : ℝ) + 1) / (T : ℝ) + (1 / 2 : ℝ) ^ b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hT_pos]

/-! ### 3. Parallelogram Law and Convergence of Empirical Variance -/

/-- Variance of `empFreq m w T` under `P.outDist (T + m)`. -/
noncomputable def empFreqVar (P : StationaryJointProcess) (m : ℕ) (w : Fin m → Bool) (T : ℕ) : ℝ :=
  ∑ y : Fin (T + m) → Bool, (P.outDist (T + m)).pmf y *
    (empFreq m w T y - (P.outDist m).pmf w) ^ 2

lemma empFreqVar_nonneg (P : StationaryJointProcess) (m : ℕ) (w : Fin m → Bool) (T : ℕ) :
    0 ≤ empFreqVar P m w T :=
  Finset.sum_nonneg fun y _ => mul_nonneg ((P.outDist _).nonneg y) (sq_nonneg _)

/-- Helper: general slice of `P.outDist L` of length `m` at offset `k` equals `P.outDist m`. -/
lemma StationaryJointProcess.outDist_slice_general (P : StationaryJointProcess)
    {L k m : ℕ} (hkm : k + m ≤ L) :
    (P.outDist L).map (fun y => vecSlice y k hkm) = P.outDist m := by
  -- Slice `[k, k + m)` is the suffix of length `m` of `vecPrefix y (k + m)`!
  have hcomp : (fun y : Fin L → Bool => vecSlice y k hkm) =
      (fun y' : Fin (k + m) → Bool => vecSlice y' k (le_refl (k + m))) ∘
      (fun y : Fin L → Bool => vecPrefix y hkm) := by
    funext y i; rfl
  rw [hcomp, ← probDist_map_comp]
  have hpref : ∀ (a b : ℕ) (hab : a ≤ b), (P.outDist b).map (fun y => vecPrefix y hab) = P.outDist a := by
    intro a b hab
    induction hab with
    | refl =>
      apply probDist_ext; intro y; unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single y]
      · have hself : vecPrefix y le_rfl = y := funext fun _ => rfl
        simp [hself]
      · intro y' _ hne
        have : vecPrefix y' le_rfl ≠ y := fun h => hne (funext fun i => congrFun h i)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    | @step r har ihr =>
      have hc : (fun y : Fin (r + 1) → Bool => vecPrefix y (Nat.le_succ_of_le har)) =
          (fun y : Fin r → Bool => vecPrefix y har) ∘ vecInit := by funext y i; rfl
      rw [hc, ← probDist_map_comp, P.outDist_init r, ihr]
  rw [hpref (k + m) L hkm]
  exact P.outDist_slice k m

/-- For any `P`, `E_{P.outDist (T + m)}[empFreq m w T Y] = (P.outDist m).pmf w`. -/
lemma empFreq_mean_eq (P : StationaryJointProcess) (m : ℕ) (w : Fin m → Bool) {T : ℕ} (hT : 1 ≤ T) :
    ∑ y : Fin (T + m) → Bool, (P.outDist (T + m)).pmf y * empFreq m w T y = (P.outDist m).pmf w := by
  unfold empFreq
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  trans ((1 / (T : ℝ)) * ∑ t : Fin T, ∑ y : Fin (T + m) → Bool,
      (P.outDist (T + m)).pmf y * if vecSlice y t.1 (by omega) = w then (1 : ℝ) else 0)
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => by ring
  · have hterm : ∀ t : Fin T,
        (∑ y : Fin (T + m) → Bool, (P.outDist (T + m)).pmf y *
          if vecSlice y t.1 (by omega) = w then (1 : ℝ) else 0) = (P.outDist m).pmf w := by
      intro t
      have hs := congrArg (fun Q => Q.pmf w) (P.outDist_slice_general (L := T + m) (k := t.1) (m := m) (by omega))
      unfold ProbDist.map at hs; dsimp only at hs
      rw [← hs]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hT_pos]

/-- Pythagorean decomposition of `empFreqVar`:
`E_Y[(empFreq - μ)^2] = E_{S,X}[E_C[(empFreq - condEmpFreq)^2]] + E_{S,X}[(condEmpFreq - μ)^2]`. -/
lemma empFreqVar_pythagoras (P : StationaryJointProcess) (m : ℕ) (w : Fin m → Bool) (T : ℕ) :
    empFreqVar P m w T =
      (∑ bx : Bool × (Fin (T + m) → Bool), (P.nu (T + m)).pmf bx *
        ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c *
          (empFreq m w T (trapdoorOut bx.1 bx.2 c) - condEmpFreq bx.1 m w T bx.2) ^ 2) +
      (∑ bx : Bool × (Fin (T + m) → Bool), (P.nu (T + m)).pmf bx *
        (condEmpFreq bx.1 m w T bx.2 - (P.outDist m).pmf w) ^ 2) := by
  classical
  set μ := (P.outDist m).pmf w
  -- Express `empFreqVar` as expectation over `(bx, c)`!
  have hLHS : empFreqVar P m w T =
      ∑ bx : Bool × (Fin (T + m) → Bool), (P.nu (T + m)).pmf bx *
        ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c *
          (empFreq m w T (trapdoorOut bx.1 bx.2 c) - μ) ^ 2 := by
    have hQ : P.outDist (T + m) = Q_nu (P.nu (T + m)) := rfl
    unfold empFreqVar; rw [hQ]
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod
    dsimp only
    trans (∑ z : (Bool × (Fin (T + m) → Bool)) × (Fin (T + m) → Bool),
        ((P.nu (T + m)).pmf z.1 * (coinDist (T + m)).pmf z.2) *
          (empFreq m w T (trapdoorOut z.1.1 z.1.2 z.2) - μ) ^ 2)
    · trans (∑ y : Fin (T + m) → Bool, ∑ bx : Bool × (Fin (T + m) → Bool),
          ∑ z : (Bool × (Fin (T + m) → Bool)) × (Fin (T + m) → Bool),
            if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) then
              ((P.nu (T + m)).pmf z.1 * (coinDist (T + m)).pmf z.2) * (empFreq m w T y - μ) ^ 2
            else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext bx; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single z.1]
        · rw [Finset.sum_eq_single (trapdoorOut z.1.1 z.1.2 z.2)]
          · simp
          · intro y _ hne; simp [Prod.mk.injEq, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro bx _ hne; apply Finset.sum_eq_zero; intro y _; simp [Prod.mk.injEq, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bx _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  rw [hLHS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun bx _ => ?_
  rw [← mul_add]; congr 1
  set g := condEmpFreq bx.1 m w T bx.2
  have hg : ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c *
      (empFreq m w T (trapdoorOut bx.1 bx.2 c) - g) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (coinDist _).sum_one, one_mul]
    rw [← condEmpFreq_eq_avg]; ring
  have hexp : ∀ c : Fin (T + m) → Bool,
      (empFreq m w T (trapdoorOut bx.1 bx.2 c) - μ) ^ 2 =
        (empFreq m w T (trapdoorOut bx.1 bx.2 c) - g) ^ 2 +
          2 * (g - μ) * (empFreq m w T (trapdoorOut bx.1 bx.2 c) - g) + (g - μ) ^ 2 := fun _ => by ring
  simp_rw [hexp, mul_add, Finset.sum_add_distrib]
  have hmid : (∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c *
      (2 * (g - μ) * (empFreq m w T (trapdoorOut bx.1 bx.2 c) - g))) = 0 := by
    trans (2 * (g - μ) * ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c *
        (empFreq m w T (trapdoorOut bx.1 bx.2 c) - g))
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    · rw [hg, mul_zero]
  have hlast : (∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c * (g - μ) ^ 2) = (g - μ) ^ 2 := by
    rw [← Finset.sum_mul, (coinDist _).sum_one, one_mul]
  linarith

/-- Pointwise Cesàro comparison: averaging `empFreq_K` over shifts `s = 0..M-1` equals `empFreq_M`
up to `K / M`! -/
private lemma empFreq_cesaro_diff_le (m : ℕ) (w : Fin m → Bool) {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (y : Fin (M + K + m) → Bool) :
    |(1 / (M : ℝ)) * (∑ s : Fin M, empFreq m w K (vecSlice y s.1 (by omega))) -
      empFreq m w M (vecPrefix y (by omega : M + m ≤ M + K + m))| ≤ (K : ℝ) / (M : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let I : ℕ → ℝ := fun u => if h : u + m ≤ M + K + m then (if vecSlice y u h = w then 1 else 0) else 0
  have hI01 : ∀ u, 0 ≤ I u ∧ I u ≤ 1 := fun u => by unfold I; split_ifs <;> norm_num
  have hLHS : (1 / (M : ℝ)) * (∑ s : Fin M, empFreq m w K (vecSlice y s.1 (by omega))) =
      (1 / ((M : ℝ) * (K : ℝ))) * ∑ t : Fin K, ∑ s : Fin M, I (s.1 + t.1) := by
    unfold empFreq
    simp_rw [← Finset.mul_sum]
    rw [← mul_assoc, Finset.sum_comm]
    have hmul : (1 / (M : ℝ)) * (1 / (K : ℝ)) = 1 / ((M : ℝ) * (K : ℝ)) := by ring
    rw [hmul]; congr 1
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    unfold I
    have hs2 := s.2; have ht2 := t.2
    rw [dif_pos (by omega : s.1 + t.1 + m ≤ M + K + m)]
    have hvs : vecSlice (k := m) (vecSlice (k := K + m) y s.1 (by omega : s.1 + (K + m) ≤ M + K + m)) t.1 (by omega) =
        vecSlice (k := m) y (s.1 + t.1) (by omega) := by
      funext i; have hi2 := i.2; unfold vecSlice; congr 1; apply Fin.ext; dsimp only; omega
    rw [hvs]
  have hRHS : empFreq m w M (vecPrefix y (by omega : M + m ≤ M + K + m)) =
      (1 / ((M : ℝ) * (K : ℝ))) * ∑ _t : Fin K, ∑ s : Fin M, I s.1 := by
    unfold empFreq
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (∑ s : Fin M, if vecSlice (vecPrefix y (by omega : M + m ≤ M + K + m)) s.1 (by omega) = w then (1 : ℝ) else 0) =
        ∑ s : Fin M, I s.1 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold I; rw [dif_pos (by omega : s.1 + m ≤ M + K + m)]; rfl
    rw [h1]; field_simp [ne_of_gt hK_pos, ne_of_gt hM_pos]
  rw [hLHS, hRHS, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((M : ℝ) * (K : ℝ)))]
  -- For each `t : Fin K`, `|∑_{s=0}^{M-1} I(s + t) - ∑_{s=0}^{M-1} I(s)| ≤ t ≤ K`!
  have ht_diff : ∀ t : Fin K, |∑ s : Fin M, I (s.1 + t.1) - ∑ s : Fin M, I s.1| ≤ (K : ℝ) := by
    intro t
    have hshift : ∀ r : ℕ, |∑ s : Fin M, I (s.1 + r) - ∑ s : Fin M, I s.1| ≤ (r : ℝ) := by
      intro r; induction r with
      | zero => simp
      | succ r ihr =>
        have h1step : |∑ s : Fin M, I (s.1 + (r + 1)) - ∑ s : Fin M, I (s.1 + r)| ≤ 1 := by
          obtain ⟨m0, rfl⟩ : ∃ m0, M = m0 + 1 := ⟨M - 1, by omega⟩
          have htel : ∑ s : Fin (m0 + 1), I (s.1 + (r + 1)) - ∑ s : Fin (m0 + 1), I (s.1 + r) =
              I (m0 + 1 + r) - I r := by
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
            have hmid : (∑ i : Fin m0, I (i.castSucc.1 + (r + 1))) = ∑ i : Fin m0, I (i.succ.1 + r) := by
              refine Finset.sum_congr rfl fun i _ => by congr 1; simp; omega
            simp only [Fin.val_last, Fin.val_zero, zero_add]
            have : m0 + (r + 1) = m0 + 1 + r := by omega
            rw [this, hmid]; ring
          rw [htel, abs_le]; constructor <;> linarith [(hI01 (m0 + 1 + r)).1, (hI01 (m0 + 1 + r)).2, (hI01 r).1, (hI01 r).2]
        have htri : |∑ s : Fin M, I (s.1 + (r + 1)) - ∑ s : Fin M, I s.1| ≤
            |∑ s : Fin M, I (s.1 + (r + 1)) - ∑ s : Fin M, I (s.1 + r)| +
            |∑ s : Fin M, I (s.1 + r) - ∑ s : Fin M, I s.1| := by
          have := abs_add_le (∑ s : Fin M, I (s.1 + (r + 1)) - ∑ s : Fin M, I (s.1 + r))
            (∑ s : Fin M, I (s.1 + r) - ∑ s : Fin M, I s.1)
          simpa [sub_add_sub_cancel] using this
        push_cast; linarith
    exact le_trans (hshift t.1) (by exact_mod_cast le_of_lt t.2)
  calc (1 / ((M : ℝ) * (K : ℝ))) * |∑ t : Fin K, (∑ s : Fin M, I (s.1 + t.1) - ∑ s : Fin M, I s.1)|
      ≤ (1 / ((M : ℝ) * (K : ℝ))) * ∑ t : Fin K, |∑ s : Fin M, I (s.1 + t.1) - ∑ s : Fin M, I s.1| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((M : ℝ) * (K : ℝ))) * ∑ _t : Fin K, (K : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ht_diff t) (by positivity)
    _ = (K : ℝ) / (M : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hK_pos, ne_of_gt hM_pos]

/-- Convexity of `x ↦ x^2` on finite averages: `((1/M) ∑_{s : Fin M} f s)^2 ≤ (1/M) ∑_s (f s)^2`. -/
private lemma sq_avg_le_avg_sq {M : ℕ} (hM : 1 ≤ M) (f : Fin M → ℝ) :
    ((1 / (M : ℝ)) * ∑ s : Fin M, f s) ^ 2 ≤ (1 / (M : ℝ)) * ∑ s : Fin M, (f s) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hnn : 0 ≤ ∑ s : Fin M, (f s - (1 / (M : ℝ)) * ∑ t : Fin M, f t) ^ 2 :=
    Finset.sum_nonneg fun s _ => sq_nonneg _
  set a := (1 / (M : ℝ)) * ∑ t : Fin M, f t
  have hexp : (∑ s : Fin M, (f s - a) ^ 2) = (∑ s : Fin M, (f s) ^ 2) - (M : ℝ) * a ^ 2 := by
    have h1 : ∀ s : Fin M, (f s - a) ^ 2 = (f s) ^ 2 - 2 * a * f s + a ^ 2 := fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : ∑ s : Fin M, f s = (M : ℝ) * a := by
      unfold a; field_simp [ne_of_gt hM_pos]
    rw [hsum]; ring
  rw [hexp] at hnn
  have hdiv := div_le_div_of_nonneg_right (show (M : ℝ) * a ^ 2 ≤ ∑ s : Fin M, (f s) ^ 2 by linarith) (le_of_lt hM_pos)
  have hL : (M : ℝ) * a ^ 2 / (M : ℝ) = a ^ 2 := by field_simp [ne_of_gt hM_pos]
  rw [hL] at hdiv
  linarith [show (1 / (M : ℝ)) * ∑ s : Fin M, (f s) ^ 2 = (∑ s : Fin M, (f s) ^ 2) / (M : ℝ) by ring]

/-- Limit of `empFreqVar`: `v_T → L := ⨅ n, v (n + 1)` as `T → ∞`, and for any `1 ≤ T₁ ≤ T₂`,
`E[(empFreq_{T₁}(prefix) - empFreq_{T₂})^2] ≤ 2 * (v_{T₁} - L) + 2 * (v_{T₂} - L)`. -/
lemma empFreqVar_limit_and_cauchy (P : StationaryJointProcess) (m : ℕ) (w : Fin m → Bool) :
    let L := ⨅ n : ℕ, empFreqVar P m w (n + 1)
    Filter.Tendsto (fun T : ℕ => empFreqVar P m w T) Filter.atTop (nhds L) ∧
    ∀ {T₁ T₂ : ℕ} (h1 : 1 ≤ T₁) (h2 : T₁ ≤ T₂),
      ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y *
        (empFreq m w T₁ (vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) - empFreq m w T₂ y) ^ 2 ≤
      2 * (empFreqVar P m w T₁ - L) + 2 * (empFreqVar P m w T₂ - L) := by
  intro L
  set μ := (P.outDist m).pmf w
  have hμ0 : 0 ≤ μ := (P.outDist m).nonneg w
  have hμ1 : μ ≤ 1 := by
    calc μ ≤ ∑ z, (P.outDist m).pmf z := Finset.single_le_sum (fun z _ => (P.outDist m).nonneg z) (Finset.mem_univ w)
      _ = 1 := (P.outDist m).sum_one
  have hbdd : BddBelow (Set.range fun n : ℕ => empFreqVar P m w (n + 1)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact empFreqVar_nonneg P m w (n + 1)⟩
  have hL_le : ∀ T : ℕ, 1 ≤ T → L ≤ empFreqVar P m w T := fun T hT => by
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    exact ciInf_le hbdd k
  -- Helper: for any `1 ≤ K, M`, `v_M ≤ v_K + 3 * (K / M)`!
  have hv_le : ∀ {K M : ℕ}, 1 ≤ K → 1 ≤ M → empFreqVar P m w M ≤ empFreqVar P m w K + 3 * ((K : ℝ) / (M : ℝ)) := by
    intro K M hK hM
    -- Express `v_M` on `P.outDist (M + K + m)` via `vecPrefix`!
    have hprefM : (P.outDist (M + K + m)).map (fun y => vecPrefix y (by omega : M + m ≤ M + K + m)) =
        P.outDist (M + m) := by
      have := P.outDist_slice_general (L := M + K + m) (k := 0) (m := M + m) (by omega)
      convert this using 1
      congr 1; funext y i; simp [vecPrefix, vecSlice]
    have hvM_eq : empFreqVar P m w M =
        ∑ y : Fin (M + K + m) → Bool, (P.outDist (M + K + m)).pmf y *
          (empFreq m w M (vecPrefix y (by omega : M + m ≤ M + K + m)) - μ) ^ 2 := by
      unfold empFreqVar; rw [← hprefM]
      unfold ProbDist.map; dsimp only
      trans (∑ y : Fin (M + K + m) → Bool, ∑ y' : Fin (M + m) → Bool,
          if vecPrefix y (by omega) = y' then (P.outDist (M + K + m)).pmf y * (empFreq m w M y' - μ) ^ 2 else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (vecPrefix y (by omega))]
        · simp
        · intro y' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Compare `(empFreq_M - μ)^2` with `((1/M) ∑_s (empFreq_K(slice s) - μ))^2`!
    have hpt : ∀ y : Fin (M + K + m) → Bool,
        (empFreq m w M (vecPrefix y (by omega)) - μ) ^ 2 ≤
          ((1 / (M : ℝ)) * ∑ s : Fin M, (empFreq m w K (vecSlice y s.1 (by omega)) - μ)) ^ 2 +
            3 * ((K : ℝ) / (M : ℝ)) := by
      intro y
      set a := empFreq m w M (vecPrefix y (by omega)) - μ
      set b := (1 / (M : ℝ)) * ∑ s : Fin M, (empFreq m w K (vecSlice y s.1 (by omega)) - μ)
      have ha_le : |a| ≤ 1 := by
        rw [abs_le]; constructor <;>
          linarith [empFreq_nonneg m w M (vecPrefix y (by omega : M + m ≤ M + K + m)),
            empFreq_le_one m w hM (vecPrefix y (by omega : M + m ≤ M + K + m))]
      have hb_le : |b| ≤ 1 := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
        calc |b| = (1 / (M : ℝ)) * |∑ s : Fin M, (empFreq m w K (vecSlice y s.1 (by omega)) - μ)| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (1 / (M : ℝ)) * ∑ s : Fin M, |empFreq m w K (vecSlice y s.1 (by omega)) - μ| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (M : ℝ)) * ∑ _s : Fin M, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
              rw [abs_le]; constructor <;>
                linarith [empFreq_nonneg m w K (vecSlice y s.1 (by omega : s.1 + (K + m) ≤ M + K + m)),
                  empFreq_le_one m w hK (vecSlice y s.1 (by omega : s.1 + (K + m) ≤ M + K + m))]
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
              field_simp [ne_of_gt hM_pos]
      have hab : |a - b| ≤ (K : ℝ) / (M : ℝ) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
        have hb_eq : b = (1 / (M : ℝ)) * (∑ s : Fin M, empFreq m w K (vecSlice y s.1 (by omega))) - μ := by
          unfold b
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hM_pos]
        have hdiff : a - b = -( (1 / (M : ℝ)) * (∑ s : Fin M, empFreq m w K (vecSlice y s.1 (by omega))) -
            empFreq m w M (vecPrefix y (by omega)) ) := by rw [hb_eq]; unfold a; ring
        rw [hdiff, abs_neg]
        exact empFreq_cesaro_diff_le m w hK hM y
      have hsq : a ^ 2 - b ^ 2 ≤ |a - b| * (|a| + |b|) := by
        calc a ^ 2 - b ^ 2 ≤ |a ^ 2 - b ^ 2| := le_abs_self _
          _ = |(a - b) * (a + b)| := by ring_nf
          _ = |a - b| * |a + b| := abs_mul _ _
          _ ≤ |a - b| * (|a| + |b|) := mul_le_mul_of_nonneg_left (abs_add_le a b) (abs_nonneg _)
      have hKM_nn : (0 : ℝ) ≤ (K : ℝ) / (M : ℝ) := by positivity
      have h2 : |a - b| * (|a| + |b|) ≤ ((K : ℝ) / (M : ℝ)) * 2 :=
        mul_le_mul hab (by linarith) (by positivity) hKM_nn
      linarith
    -- Average `sq_avg_le_avg_sq` over `y ~ P.outDist (M + K + m)` and use stationarity `outDist_slice_general`!
    have havg_sq : (∑ y : Fin (M + K + m) → Bool, (P.outDist (M + K + m)).pmf y *
          ((1 / (M : ℝ)) * ∑ s : Fin M, (empFreq m w K (vecSlice y s.1 (by omega)) - μ)) ^ 2) ≤
        empFreqVar P m w K := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      calc _ ≤ ∑ y : Fin (M + K + m) → Bool, (P.outDist (M + K + m)).pmf y *
              ((1 / (M : ℝ)) * ∑ s : Fin M, (empFreq m w K (vecSlice y s.1 (by omega)) - μ) ^ 2) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (sq_avg_le_avg_sq hM _) ((P.outDist _).nonneg y)
        _ = (1 / (M : ℝ)) * ∑ s : Fin M, ∑ y : Fin (M + K + m) → Bool,
              (P.outDist (M + K + m)).pmf y * (empFreq m w K (vecSlice y s.1 (by omega)) - μ) ^ 2 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring
        _ = (1 / (M : ℝ)) * ∑ _s : Fin M, empFreqVar P m w K := by
            congr 1; refine Finset.sum_congr rfl fun s _ => ?_
            have hsl := P.outDist_slice_general (L := M + K + m) (k := s.1) (m := K + m) (by omega)
            unfold empFreqVar; rw [← hsl]; unfold ProbDist.map; dsimp only
            trans (∑ y : Fin (M + K + m) → Bool, ∑ y' : Fin (K + m) → Bool,
                if vecSlice y s.1 (by omega) = y' then
                  (P.outDist (M + K + m)).pmf y * (empFreq m w K y' - μ) ^ 2
                else 0)
            · refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single (vecSlice y s.1 (by omega))]
              · simp
              · intro y' _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y' _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        _ = empFreqVar P m w K := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hM_pos]
    rw [hvM_eq]
    calc _ ≤ ∑ y : Fin (M + K + m) → Bool, (P.outDist (M + K + m)).pmf y *
            (((1 / (M : ℝ)) * ∑ s : Fin M, (empFreq m w K (vecSlice y s.1 (by omega)) - μ)) ^ 2 +
              3 * ((K : ℝ) / (M : ℝ))) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) ((P.outDist _).nonneg y)
      _ = (∑ y : Fin (M + K + m) → Bool, (P.outDist (M + K + m)).pmf y *
            ((1 / (M : ℝ)) * ∑ s : Fin M, (empFreq m w K (vecSlice y s.1 (by omega)) - μ)) ^ 2) +
          3 * ((K : ℝ) / (M : ℝ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (P.outDist _).sum_one, one_mul]
      _ ≤ empFreqVar P m w K + 3 * ((K : ℝ) / (M : ℝ)) := by linarith
  constructor
  · -- Part 1: `empFreqVar P m w T → L`
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n0, hn0⟩ := exists_lt_of_ciInf_lt (show L < L + ε / 2 by linarith)
    set K := n0 + 1
    obtain ⟨M0, hM0⟩ := exists_nat_gt (6 * (K : ℝ) / ε)
    refine ⟨max M0 1, fun M hM => ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hM_gt : 6 * (K : ℝ) / ε < (M : ℝ) := lt_of_lt_of_le hM0 (by exact_mod_cast le_trans (le_max_left _ _) hM)
    have h3KM : 3 * ((K : ℝ) / (M : ℝ)) < ε / 2 := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      rw [mul_div_assoc', div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hε).mp hM_gt
      linarith
    have h1 := hv_le (show 1 ≤ K by omega) hM1
    have h2 := hL_le M hM1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · -- Part 2: Parallelogram Cauchy bound for `1 ≤ T₁ ≤ T₂`!
    intro T₁ T₂ h1 h12
    have h2 : 1 ≤ T₂ := le_trans h1 h12
    let f1 : (Fin (T₂ + m) → Bool) → ℝ := fun y => empFreq m w T₁ (vecPrefix y (by omega)) - μ
    let f2 : (Fin (T₂ + m) → Bool) → ℝ := fun y => empFreq m w T₂ y - μ
    let hmid : (Fin (T₂ + m) → Bool) → ℝ := fun y => (f1 y + f2 y) / 2
    -- Parallelogram identity: `E[hmid^2] + (1/4) E[(f1 - f2)^2] = (v_{T₁} + v_{T₂}) / 2`
    have hEf1 : ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y * (f1 y) ^ 2 = empFreqVar P m w T₁ := by
      have hpref : (P.outDist (T₂ + m)).map (fun y => vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) = P.outDist (T₁ + m) := by
        have := P.outDist_slice_general (L := T₂ + m) (k := 0) (m := T₁ + m) (by omega)
        convert this using 1; congr 1; funext y i; simp [vecPrefix, vecSlice]
      unfold empFreqVar; rw [← hpref]; unfold ProbDist.map; dsimp only
      trans (∑ y : Fin (T₂ + m) → Bool, ∑ y' : Fin (T₁ + m) → Bool,
          if vecPrefix y (by omega) = y' then (P.outDist (T₂ + m)).pmf y * (empFreq m w T₁ y' - μ) ^ 2 else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (vecPrefix y (by omega))]
        · simp [f1]
        · intro y' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have hpara : (∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y * (hmid y) ^ 2) +
        (1 / 4 : ℝ) * (∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y * (f1 y - f2 y) ^ 2) =
        (empFreqVar P m w T₁ + empFreqVar P m w T₂) / 2 := by
      rw [← hEf1]; unfold empFreqVar
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_; unfold hmid f2; ring
    -- Lower bound `E[hmid^2] ≥ L` by Cesàro averaging `hmid` over `M` shifts and sending `M → ∞`!
    have hEh_ge : L ≤ ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y * (hmid y) ^ 2 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (6 * (T₂ : ℝ) / ε)
      set M' := max M 1
      have hM'1 : 1 ≤ M' := le_max_right _ _
      have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast (show 0 < M' by omega)
      have h3T2 : 3 * ((T₂ : ℝ) / (M' : ℝ)) ≤ ε := by
        have hM'_gt : 6 * (T₂ : ℝ) / ε < (M' : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
        have := (div_lt_iff₀ hε).mp hM'_gt
        rw [mul_div_assoc', div_le_iff₀ hM'_pos]; linarith
      -- Compare `empFreq_{M'}` with `(1/M') ∑_s hmid(slice s)` on `P.outDist (M' + T₂ + m)`!
      have hprefM : (P.outDist (M' + T₂ + m)).map (fun y => vecPrefix y (by omega : M' + m ≤ M' + T₂ + m)) =
          P.outDist (M' + m) := by
        have := P.outDist_slice_general (L := M' + T₂ + m) (k := 0) (m := M' + m) (by omega)
        convert this using 1; congr 1; funext y i; simp [vecPrefix, vecSlice]
      have hvM_eq : empFreqVar P m w M' =
          ∑ y : Fin (M' + T₂ + m) → Bool, (P.outDist (M' + T₂ + m)).pmf y *
            (empFreq m w M' (vecPrefix y (by omega : M' + m ≤ M' + T₂ + m)) - μ) ^ 2 := by
        unfold empFreqVar; rw [← hprefM]; unfold ProbDist.map; dsimp only
        trans (∑ y : Fin (M' + T₂ + m) → Bool, ∑ y' : Fin (M' + m) → Bool,
            if vecPrefix y (by omega) = y' then (P.outDist (M' + T₂ + m)).pmf y * (empFreq m w M' y' - μ) ^ 2 else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (vecPrefix y (by omega))]
          · simp
          · intro y' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hpt : ∀ y : Fin (M' + T₂ + m) → Bool,
          (empFreq m w M' (vecPrefix y (by omega)) - μ) ^ 2 ≤
            ((1 / (M' : ℝ)) * ∑ s : Fin M', hmid (vecSlice y s.1 (by omega))) ^ 2 +
              3 * ((T₂ : ℝ) / (M' : ℝ)) := by
        intro y
        set a := empFreq m w M' (vecPrefix y (by omega)) - μ
        set b := (1 / (M' : ℝ)) * ∑ s : Fin M', hmid (vecSlice y s.1 (by omega))
        have ha_le : |a| ≤ 1 := by
          rw [abs_le]; constructor <;>
            linarith [empFreq_nonneg m w M' (vecPrefix y (by omega : M' + m ≤ M' + T₂ + m)),
              empFreq_le_one m w hM'1 (vecPrefix y (by omega : M' + m ≤ M' + T₂ + m))]
        have hb_le : |b| ≤ 1 := by
          calc |b| = (1 / (M' : ℝ)) * |∑ s : Fin M', hmid (vecSlice y s.1 (by omega))| := by
                rw [abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ (1 / (M' : ℝ)) * ∑ s : Fin M', |hmid (vecSlice y s.1 (by omega))| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (1 / (M' : ℝ)) * ∑ _s : Fin M', (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
                unfold hmid f1 f2; rw [abs_le]; constructor <;>
                  linarith [empFreq_nonneg m w T₁ (vecPrefix (vecSlice y s.1 (by omega : s.1 + (T₂ + m) ≤ M' + T₂ + m)) (by omega : T₁ + m ≤ T₂ + m)),
                    empFreq_le_one m w h1 (vecPrefix (vecSlice y s.1 (by omega : s.1 + (T₂ + m) ≤ M' + T₂ + m)) (by omega : T₁ + m ≤ T₂ + m)),
                    empFreq_nonneg m w T₂ (vecSlice y s.1 (by omega : s.1 + (T₂ + m) ≤ M' + T₂ + m)),
                    empFreq_le_one m w h2 (vecSlice y s.1 (by omega : s.1 + (T₂ + m) ≤ M' + T₂ + m))]
            _ = 1 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                field_simp [ne_of_gt hM'_pos]
        have hab : |a - b| ≤ (T₂ : ℝ) / (M' : ℝ) := by
          have hb_split : b =
              ((1 / (M' : ℝ)) * ∑ s : Fin M', empFreq m w T₁ (vecSlice (vecPrefix y (by omega : M' + T₁ + m ≤ M' + T₂ + m)) s.1 (by omega)) - μ) / 2 +
              ((1 / (M' : ℝ)) * ∑ s : Fin M', empFreq m w T₂ (vecSlice y s.1 (by omega)) - μ) / 2 := by
            unfold b hmid f1 f2
            have h1_eq : ∀ s : Fin M', vecPrefix (vecSlice y s.1 (by omega : s.1 + (T₂ + m) ≤ M' + T₂ + m)) (by omega : T₁ + m ≤ T₂ + m) =
                vecSlice (vecPrefix y (by omega : M' + T₁ + m ≤ M' + T₂ + m)) s.1 (by omega) := fun s => by
              funext i; rfl
            simp_rw [h1_eq, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hM'_pos]
          have h1c := empFreq_cesaro_diff_le m w h1 hM'1 (vecPrefix y (by omega : M' + T₁ + m ≤ M' + T₂ + m))
          have h2c := empFreq_cesaro_diff_le m w h2 hM'1 y
          have hpref_eq : vecPrefix (vecPrefix y (by omega : M' + T₁ + m ≤ M' + T₂ + m)) (by omega : M' + m ≤ M' + T₁ + m) =
              vecPrefix y (by omega : M' + m ≤ M' + T₂ + m) := by funext i; rfl
          rw [hpref_eq] at h1c
          have hdiff : a - b =
              -( (1 / (M' : ℝ)) * ∑ s : Fin M', empFreq m w T₁ (vecSlice (vecPrefix y (by omega : M' + T₁ + m ≤ M' + T₂ + m)) s.1 (by omega)) -
                  empFreq m w M' (vecPrefix y (by omega)) ) / 2 +
              -( (1 / (M' : ℝ)) * ∑ s : Fin M', empFreq m w T₂ (vecSlice y s.1 (by omega)) -
                  empFreq m w M' (vecPrefix y (by omega)) ) / 2 := by
            rw [hb_split]; unfold a; ring
          rw [hdiff]
          have hT12 : (T₁ : ℝ) / (M' : ℝ) ≤ (T₂ : ℝ) / (M' : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h12) (le_of_lt hM'_pos)
          have h1c' : |-((1 / (M' : ℝ)) * ∑ s : Fin M', empFreq m w T₁ (vecSlice (vecPrefix y (by omega : M' + T₁ + m ≤ M' + T₂ + m)) s.1 (by omega)) -
              empFreq m w M' (vecPrefix y (by omega))) / (2 : ℝ)| ≤ ((T₁ : ℝ) / (M' : ℝ)) / 2 := by
            rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right h1c (by norm_num)
          have h2c' : |-((1 / (M' : ℝ)) * ∑ s : Fin M', empFreq m w T₂ (vecSlice y s.1 (by omega)) -
              empFreq m w M' (vecPrefix y (by omega))) / (2 : ℝ)| ≤ ((T₂ : ℝ) / (M' : ℝ)) / 2 := by
            rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right h2c (by norm_num)
          calc |_| ≤ _ + _ := abs_add_le _ _
            _ ≤ ((T₁ : ℝ) / (M' : ℝ)) / 2 + ((T₂ : ℝ) / (M' : ℝ)) / 2 := add_le_add h1c' h2c'
            _ ≤ (T₂ : ℝ) / (M' : ℝ) := by linarith
        have hsq : a ^ 2 - b ^ 2 ≤ |a - b| * (|a| + |b|) := by
          calc a ^ 2 - b ^ 2 ≤ |a ^ 2 - b ^ 2| := le_abs_self _
            _ = |(a - b) * (a + b)| := by ring_nf
            _ = |a - b| * |a + b| := abs_mul _ _
            _ ≤ |a - b| * (|a| + |b|) := mul_le_mul_of_nonneg_left (abs_add_le a b) (abs_nonneg _)
        have hT2M : (0 : ℝ) ≤ (T₂ : ℝ) / (M' : ℝ) := by positivity
        have h2 : |a - b| * (|a| + |b|) ≤ ((T₂ : ℝ) / (M' : ℝ)) * 2 :=
          mul_le_mul hab (by linarith) (by positivity) hT2M
        linarith
      have havg : (∑ y : Fin (M' + T₂ + m) → Bool, (P.outDist (M' + T₂ + m)).pmf y *
            ((1 / (M' : ℝ)) * ∑ s : Fin M', hmid (vecSlice y s.1 (by omega))) ^ 2) ≤
          ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y * (hmid y) ^ 2 := by
        calc _ ≤ ∑ y : Fin (M' + T₂ + m) → Bool, (P.outDist (M' + T₂ + m)).pmf y *
                ((1 / (M' : ℝ)) * ∑ s : Fin M', (hmid (vecSlice y s.1 (by omega))) ^ 2) :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (sq_avg_le_avg_sq hM'1 _) ((P.outDist _).nonneg y)
          _ = (1 / (M' : ℝ)) * ∑ s : Fin M', ∑ y : Fin (M' + T₂ + m) → Bool,
                (P.outDist (M' + T₂ + m)).pmf y * (hmid (vecSlice y s.1 (by omega))) ^ 2 := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring
          _ = (1 / (M' : ℝ)) * ∑ _s : Fin M', ∑ y : Fin (T₂ + m) → Bool,
                (P.outDist (T₂ + m)).pmf y * (hmid y) ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun s _ => ?_
              have hsl := P.outDist_slice_general (L := M' + T₂ + m) (k := s.1) (m := T₂ + m) (by omega)
              rw [← hsl]; unfold ProbDist.map; dsimp only
              trans (∑ y : Fin (M' + T₂ + m) → Bool, ∑ y' : Fin (T₂ + m) → Bool,
                  if vecSlice y s.1 (by omega) = y' then
                    (P.outDist (M' + T₂ + m)).pmf y * (hmid y') ^ 2
                  else 0)
              · refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_eq_single (vecSlice y s.1 (by omega))]
                · simp
                · intro y' _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y' _ => ?_
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          _ = ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y * (hmid y) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [ne_of_gt hM'_pos]
      have hLM := hL_le M' hM'1
      rw [hvM_eq] at hLM
      have hbound : (∑ y : Fin (M' + T₂ + m) → Bool, (P.outDist (M' + T₂ + m)).pmf y *
            (empFreq m w M' (vecPrefix y (by omega)) - μ) ^ 2) ≤
          (∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y * (hmid y) ^ 2) + 3 * ((T₂ : ℝ) / (M' : ℝ)) := by
        calc _ ≤ ∑ y : Fin (M' + T₂ + m) → Bool, (P.outDist (M' + T₂ + m)).pmf y *
                (((1 / (M' : ℝ)) * ∑ s : Fin M', hmid (vecSlice y s.1 (by omega))) ^ 2 +
                  3 * ((T₂ : ℝ) / (M' : ℝ))) :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) ((P.outDist _).nonneg y)
          _ = (∑ y : Fin (M' + T₂ + m) → Bool, (P.outDist (M' + T₂ + m)).pmf y *
                ((1 / (M' : ℝ)) * ∑ s : Fin M', hmid (vecSlice y s.1 (by omega))) ^ 2) +
              3 * ((T₂ : ℝ) / (M' : ℝ)) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (P.outDist _).sum_one, one_mul]
          _ ≤ _ := by linarith
      linarith
    have hdiff_eq : (∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y *
        (empFreq m w T₁ (vecPrefix y (by omega)) - empFreq m w T₂ y) ^ 2) =
        ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y * (f1 y - f2 y) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_; unfold f1 f2; ring
    rw [hdiff_eq]; linarith

/-! ### 4. Output Mean Ergodicity of Extreme Points of `stationarySet` -/

set_option maxHeartbeats 1600000 in
/-- **Output mean ergodicity of extreme points:**
If `P.toSpace ∈ stationarySet.extremePoints ℝ`, then for every `m ≥ 1` and `w : Fin m → Bool`,
`empFreqVar P m w T → 0` as `T → ∞`. -/
theorem extremePoint_isOutputMeanErgodic (P : StationaryJointProcess)
    (hext : P.toSpace ∈ stationarySet.extremePoints ℝ) (m : ℕ) (w : Fin m → Bool) :
    Filter.Tendsto (fun T : ℕ => empFreqVar P m w T) Filter.atTop (nhds 0) := by
  classical
  set μ := (P.outDist m).pmf w
  set L := ⨅ n : ℕ, empFreqVar P m w (n + 1)
  have ⟨hlim, hcauchy⟩ := empFreqVar_limit_and_cauchy P m w
  have hL_nn : 0 ≤ L := Real.iInf_nonneg fun n => empFreqVar_nonneg P m w (n + 1)
  suffices hL0 : L = 0 by rw [← hL0]; exact hlim
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
  -- First, `0 < μ` and `μ < 1` (since `L > 0` implies `empFreqVar > 0`, impossible if `μ ∈ {0, 1}`)!
  have hμ_ge : 0 ≤ μ := (P.outDist m).nonneg w
  have hμ_le : μ ≤ 1 := by
    calc μ ≤ ∑ z, (P.outDist m).pmf z := Finset.single_le_sum (fun z _ => (P.outDist m).nonneg z) (Finset.mem_univ w)
      _ = 1 := (P.outDist m).sum_one
  have hμ_pos : 0 < μ := by
    by_contra h0
    have hμ0 : μ = 0 := le_antisymm (not_lt.mp h0) hμ_ge
    have hv1 : empFreqVar P m w 1 = 0 := by
      have hmean := empFreq_mean_eq P m w (le_refl 1)
      rw [show (P.outDist m).pmf w = 0 from hμ0] at hmean
      unfold empFreqVar; rw [show (P.outDist m).pmf w = 0 from hμ0]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hp : (P.outDist (1 + m)).pmf y = 0
      · simp [hp]
      · have hp_pos : 0 < (P.outDist (1 + m)).pmf y := lt_of_le_of_ne ((P.outDist _).nonneg y) (Ne.symm hp)
        have hf0 : (P.outDist (1 + m)).pmf y * empFreq m w 1 y = 0 := by
          have hle := Finset.single_le_sum (f := fun z => (P.outDist (1 + m)).pmf z * empFreq m w 1 z)
            (fun z _ => mul_nonneg ((P.outDist _).nonneg z) (empFreq_nonneg m w 1 z)) (Finset.mem_univ y)
          linarith [mul_nonneg (le_of_lt hp_pos) (empFreq_nonneg m w 1 y)]
        have he0 : empFreq m w 1 y = 0 := (mul_eq_zero.mp hf0).resolve_left (ne_of_gt hp_pos)
        simp [he0]
    have hL_le1 : L ≤ empFreqVar P m w 1 := ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact empFreqVar_nonneg P m w (n + 1)⟩ 0
    linarith
  have hμ_lt1 : μ < 1 := by
    by_contra h1
    have hμ1 : μ = 1 := le_antisymm hμ_le (not_lt.mp h1)
    have hv1 : empFreqVar P m w 1 = 0 := by
      have hmean := empFreq_mean_eq P m w (le_refl 1)
      rw [show (P.outDist m).pmf w = 1 from hμ1] at hmean
      unfold empFreqVar; rw [show (P.outDist m).pmf w = 1 from hμ1]
      have hdiff_sum : ∑ y : Fin (1 + m) → Bool, (P.outDist (1 + m)).pmf y * (1 - empFreq m w 1 y) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, (P.outDist _).sum_one]; linarith
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hp : (P.outDist (1 + m)).pmf y = 0
      · simp [hp]
      · have hp_pos : 0 < (P.outDist (1 + m)).pmf y := lt_of_le_of_ne ((P.outDist _).nonneg y) (Ne.symm hp)
        have h1me : 0 ≤ 1 - empFreq m w 1 y := by linarith [empFreq_le_one m w (le_refl 1) y]
        have hf0 : (P.outDist (1 + m)).pmf y * (1 - empFreq m w 1 y) = 0 := by
          have hle := Finset.single_le_sum (f := fun z => (P.outDist (1 + m)).pmf z * (1 - empFreq m w 1 z))
            (fun z _ => mul_nonneg ((P.outDist _).nonneg z) (by linarith [empFreq_le_one m w (le_refl 1) z]))
            (Finset.mem_univ y)
          linarith [mul_nonneg (le_of_lt hp_pos) h1me]
        have he1 : empFreq m w 1 y = 1 := by
          have := (mul_eq_zero.mp hf0).resolve_left (ne_of_gt hp_pos); linarith
        simp [he1]
    have hL_le1 : L ≤ empFreqVar P m w 1 := ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact empFreqVar_nonneg P m w (n + 1)⟩ 0
    linarith
  -- Step 1: Pick a fixed `T₁ ≥ 1` large enough that:
  -- (a) `v_{T₁} ≤ L + L / 100`,
  -- (b) coin-mixing + `condEmpFreq - phiFreq` error at `T₁` is tiny: `E[(empFreq_{T₁} - phiFreq_{T₁})^2] ≤ L / 100`!
  obtain ⟨b0, hb0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < L / 400 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hv_ev : ∀ᶠ T : ℕ in Filter.atTop, empFreqVar P m w T < L + L / 100 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨T_v, hT_v⟩ := Filter.eventually_atTop.mp hv_ev
  obtain ⟨T_c, hT_c⟩ := exists_nat_gt ((2 * ((m + b0 : ℕ) : ℝ) + 1) / (L / 400))
  obtain ⟨T_p, hT_p⟩ := exists_nat_gt (4 / Real.sqrt (L / 400))
  set T₁ := max (max T_v T_c) (max T_p 1)
  have hT₁1 : 1 ≤ T₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hvT₁ : empFreqVar P m w T₁ < L + L / 100 := hT_v T₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Helper: `E_{P.nu (T + m)}[phiFreq m w T X]` is within `2/T` of `μ`!
  let μPhi : ℕ → ℝ := fun T => ∑ bx : Bool × (Fin (T + m) → Bool), (P.nu (T + m)).pmf bx * phiFreq m w T bx.2
  have hμPhi_diff : ∀ {T : ℕ}, 1 ≤ T → |μPhi T - μ| ≤ 2 / (T : ℝ) := by
    intro T hT
    have hmean_cond : ∑ bx : Bool × (Fin (T + m) → Bool), (P.nu (T + m)).pmf bx * condEmpFreq bx.1 m w T bx.2 = μ := by
      have hm := empFreq_mean_eq P m w hT
      change _ = (P.outDist m).pmf w
      rw [← hm]; unfold StationaryJointProcess.outDist Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod
      dsimp only
      symm
      trans (∑ z : (Bool × (Fin (T + m) → Bool)) × (Fin (T + m) → Bool),
          ((P.nu (T + m)).pmf z.1 * (coinDist (T + m)).pmf z.2) * empFreq m w T (trapdoorOut z.1.1 z.1.2 z.2))
      · trans (∑ y : Fin (T + m) → Bool, ∑ bx : Bool × (Fin (T + m) → Bool),
            ∑ z : (Bool × (Fin (T + m) → Bool)) × (Fin (T + m) → Bool),
              if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) then
                ((P.nu (T + m)).pmf z.1 * (coinDist (T + m)).pmf z.2) * empFreq m w T y
              else 0)
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun bx _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]
          conv_lhs => arg 2; ext bx; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single z.1]
          · rw [Finset.sum_eq_single (trapdoorOut z.1.1 z.1.2 z.2)]
            · simp
            · intro y _ hne; simp [Prod.mk.injEq, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro bx _ hne; apply Finset.sum_eq_zero; intro y _; simp [Prod.mk.injEq, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [condEmpFreq_eq_avg, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    rw [← hmean_cond]; unfold μPhi; rw [← Finset.sum_sub_distrib]
    calc |∑ bx : Bool × (Fin (T + m) → Bool),
            ((P.nu (T + m)).pmf bx * phiFreq m w T bx.2 - (P.nu (T + m)).pmf bx * condEmpFreq bx.1 m w T bx.2)|
        ≤ ∑ bx : Bool × (Fin (T + m) → Bool),
            |(P.nu (T + m)).pmf bx * (phiFreq m w T bx.2 - condEmpFreq bx.1 m w T bx.2)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun bx _ => by rw [mul_sub])
      _ ≤ ∑ bx : Bool × (Fin (T + m) → Bool), (P.nu (T + m)).pmf bx * (2 / (T : ℝ)) := by
          refine Finset.sum_le_sum fun bx _ => ?_
          rw [abs_mul, abs_of_nonneg ((P.nu _).nonneg bx), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (condEmpFreq_sub_phiFreq_le bx.1 m w hT bx.2) ((P.nu _).nonneg bx)
      _ = 2 / (T : ℝ) := by rw [← Finset.sum_mul, (P.nu _).sum_one, one_mul]
  -- Step 2: For all sufficiently large `T` (so `μPhi T ∈ (μ/2, (1+μ)/2)`), construct tilted
  -- `q_T, r_T ∈ ProcessCube` with `μPhi T • q_T + (1 - μPhi T) • r_T = P.toSpace`!
  let ProcessCube : Set ProcessSpace :=
    Set.pi Set.univ fun n : ℕ => Set.pi Set.univ fun _ : Bool × (Fin n → Bool) => Set.Icc (0 : ℝ) 1
  have hCube_compact : IsCompact ProcessCube :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  -- Pick `T_start ≥ T₁` so `2 / T_start ≤ min (μ / 2) ((1 - μ) / 2)`!
  obtain ⟨T_m, hT_m⟩ := exists_nat_gt (2 / min (μ / 2) ((1 - μ) / 2))
  set T_start := max (max T₁ T_m) 1
  have hμPhi_in : ∀ T : ℕ, T_start ≤ T → μ / 2 ≤ μPhi T ∧ μPhi T ≤ (1 + μ) / 2 := by
    intro T hT
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have h2T : 2 / (T : ℝ) ≤ min (μ / 2) ((1 - μ) / 2) := by
      have hm_pos : 0 < min (μ / 2) ((1 - μ) / 2) := lt_min (by linarith) (by linarith)
      have hgt : 2 / min (μ / 2) ((1 - μ) / 2) < (T : ℝ) :=
        lt_of_lt_of_le hT_m (by exact_mod_cast le_trans (le_max_right T₁ T_m) (le_trans (le_max_left _ _) hT))
      rw [div_le_iff₀ hT_pos]
      have := (div_lt_iff₀ hm_pos).mp hgt
      linarith
    have hd := abs_le.mp (hμPhi_diff hT1)
    have hm1 : min (μ / 2) ((1 - μ) / 2) ≤ μ / 2 := min_le_left _ _
    have hm2 : min (μ / 2) ((1 - μ) / 2) ≤ (1 - μ) / 2 := min_le_right _ _
    constructor <;> linarith
  -- Define `qSeq T, rSeq T : ProcessSpace` for `T : ℕ` (meaningful for `T ≥ T_start`)!
  let qSeq : ℕ → ProcessSpace := fun T k bx =>
    if T_start ≤ T then
      (1 / μPhi T) * ∑ x_ext : Fin (k + T + m) → Bool,
        if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then
          (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m))
        else 0
    else P.toSpace k bx
  let rSeq : ℕ → ProcessSpace := fun T k bx =>
    if T_start ≤ T then
      (1 / (1 - μPhi T)) * ∑ x_ext : Fin (k + T + m) → Bool,
        if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then
          (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m)))
        else 0
    else P.toSpace k bx
  -- Check `qSeq T ∈ ProcessCube` and `rSeq T ∈ ProcessCube`!
  have hqr_cube : ∀ T : ℕ, (qSeq T, rSeq T) ∈ ProcessCube ×ˢ ProcessCube := by
    intro T
    by_cases hT : T_start ≤ T
    · have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
      have ⟨hμlo, hμhi⟩ := hμPhi_in T hT
      have hμT_pos : 0 < μPhi T := by linarith
      have h1mμ_pos : 0 < 1 - μPhi T := by linarith
      -- Total sum of `qSeq T k` is 1 (and hence each entry is in `[0, 1]`)!
      have hsum_q : ∀ k : ℕ, ∑ bx : Bool × (Fin k → Bool), qSeq T k bx = 1 := by
        intro k
        simp only [qSeq, if_pos hT, ← Finset.mul_sum]
        have htot : (∑ bx : Bool × (Fin k → Bool), ∑ x_ext : Fin (k + T + m) → Bool,
            if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then
              (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m))
            else 0) = μPhi T := by
          rw [Fintype.sum_prod_type]
          trans (∑ b : Bool, ∑ x_ext : Fin (k + T + m) → Bool,
              (P.nu (k + T + m)).pmf (b, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m)))
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x_ext _ => ?_
            rw [Finset.sum_eq_single (vecPrefix x_ext (by omega))]
            · simp
            · intro xk _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · trans (∑ bx : Bool × (Fin (k + T + m) → Bool),
                (P.nu (k + T + m)).pmf bx * phiFreq m w T (vecPrefix bx.2 (by omega : T + m ≤ k + T + m)))
            · exact (Fintype.sum_prod_type (fun bx : Bool × (Fin (k + T + m) → Bool) =>
                (P.nu (k + T + m)).pmf bx * phiFreq m w T (vecPrefix bx.2 (by omega : T + m ≤ k + T + m)))).symm
            · have hcons := P.consistent_le (show T + m ≤ k + T + m by omega)
              unfold μPhi; rw [← hcons]; unfold ProbDist.map; dsimp only
              trans (∑ bx : Bool × (Fin (k + T + m) → Bool), ∑ bx' : Bool × (Fin (T + m) → Bool),
                  if (bx.1, vecPrefix bx.2 (by omega)) = bx' then
                    (P.nu (k + T + m)).pmf bx * phiFreq m w T bx'.2
                  else 0)
              · refine Finset.sum_congr rfl fun bx _ => ?_
                rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 (by omega))]
                · simp
                · intro bx' _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun bx' _ => ?_
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
        rw [htot]; field_simp [ne_of_gt hμT_pos]
      have hsum_r : ∀ k : ℕ, ∑ bx : Bool × (Fin k → Bool), rSeq T k bx = 1 := by
        intro k
        simp only [rSeq, if_pos hT, ← Finset.mul_sum]
        have htot : (∑ bx : Bool × (Fin k → Bool), ∑ x_ext : Fin (k + T + m) → Bool,
            if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then
              (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m)))
            else 0) = 1 - μPhi T := by
          rw [Fintype.sum_prod_type]
          trans (∑ b : Bool, ∑ x_ext : Fin (k + T + m) → Bool,
              (P.nu (k + T + m)).pmf (b, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m))))
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x_ext _ => ?_
            rw [Finset.sum_eq_single (vecPrefix x_ext (by omega))]
            · simp
            · intro xk _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · trans (∑ bx : Bool × (Fin (k + T + m) → Bool),
                (P.nu (k + T + m)).pmf bx * (1 - phiFreq m w T (vecPrefix bx.2 (by omega : T + m ≤ k + T + m))))
            · exact (Fintype.sum_prod_type (fun bx : Bool × (Fin (k + T + m) → Bool) =>
                (P.nu (k + T + m)).pmf bx * (1 - phiFreq m w T (vecPrefix bx.2 (by omega : T + m ≤ k + T + m))))).symm
            · have hcons := P.consistent_le (show T + m ≤ k + T + m by omega)
              have h1 : (∑ bx : Bool × (Fin (k + T + m) → Bool), (P.nu (k + T + m)).pmf bx) = 1 := (P.nu _).sum_one
              have h2 : (∑ bx : Bool × (Fin (k + T + m) → Bool), (P.nu (k + T + m)).pmf bx *
                  phiFreq m w T (vecPrefix bx.2 (by omega : T + m ≤ k + T + m))) = μPhi T := by
                unfold μPhi; rw [← hcons]; unfold ProbDist.map; dsimp only
                trans (∑ bx : Bool × (Fin (k + T + m) → Bool), ∑ bx' : Bool × (Fin (T + m) → Bool),
                    if (bx.1, vecPrefix bx.2 (by omega)) = bx' then
                      (P.nu (k + T + m)).pmf bx * phiFreq m w T bx'.2
                    else 0)
                · refine Finset.sum_congr rfl fun bx _ => ?_
                  rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 (by omega))]
                  · simp
                  · intro bx' _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun bx' _ => ?_
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; linarith
        rw [htot]; field_simp [ne_of_gt h1mμ_pos]
      have hq_nn : ∀ k bx, 0 ≤ qSeq T k bx := fun k bx => by
        simp only [qSeq, if_pos hT]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x_ext _ => by
          split_ifs <;> [exact mul_nonneg ((P.nu _).nonneg _) (phiFreq_nonneg m w T _); exact le_rfl])
      have hr_nn : ∀ k bx, 0 ≤ rSeq T k bx := fun k bx => by
        simp only [rSeq, if_pos hT]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x_ext _ => by
          split_ifs <;> [exact mul_nonneg ((P.nu _).nonneg _)
            (by linarith [phiFreq_le_one m w hT1 (vecPrefix x_ext (by omega : T + m ≤ k + T + m))]); exact le_rfl])
      exact ⟨fun k _ bx _ => ⟨hq_nn k bx, by
          calc qSeq T k bx ≤ ∑ z, qSeq T k z := Finset.single_le_sum (fun z _ => hq_nn k z) (Finset.mem_univ bx)
            _ = 1 := hsum_q k⟩,
        fun k _ bx _ => ⟨hr_nn k bx, by
          calc rSeq T k bx ≤ ∑ z, rSeq T k z := Finset.single_le_sum (fun z _ => hr_nn k z) (Finset.mem_univ bx)
            _ = 1 := hsum_r k⟩⟩
    · simp only [qSeq, rSeq, if_neg hT]
      have hP_cube : P.toSpace ∈ ProcessCube := fun k _ bx _ =>
        ⟨(P.nu k).nonneg bx, by
          calc (P.nu k).pmf bx ≤ ∑ z, (P.nu k).pmf z :=
                Finset.single_le_sum (fun z _ => (P.nu k).nonneg z) (Finset.mem_univ bx)
            _ = 1 := (P.nu k).sum_one⟩
      exact ⟨hP_cube, hP_cube⟩
  -- Extract a cluster point `(q, r) ∈ ProcessCube ×ˢ ProcessCube` as `T → ∞`!
  obtain ⟨⟨q, r⟩, ⟨hq_cube, hr_cube⟩, hclust⟩ :=
    (hCube_compact.prod hCube_compact).exists_clusterPt (f := Filter.map (fun T => (qSeq T, rSeq T)) Filter.atTop)
      (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hqr_cube)))
  -- Prove `q ∈ stationarySet` and `r ∈ stationarySet`, and `μ • q + (1 - μ) • r = P.toSpace`!
  -- Coordinate continuity helper: if `F` is continuous and `F (qSeq T, rSeq T) → a`, then `F (q, r) = a`.
  have hlim_coord : ∀ (F : ProcessSpace × ProcessSpace → ℝ), Continuous F →
      ∀ (a : ℝ), Filter.Tendsto (fun T => F (qSeq T, rSeq T)) Filter.atTop (nhds a) → F (q, r) = a := by
    intro F hF a hFa
    have hcl_F : ClusterPt (F (q, r)) (Filter.map (fun T => F (qSeq T, rSeq T)) Filter.atTop) := by
      have h1 := hclust.map hF.continuousAt tendsto_map
      simpa [Filter.map_map, Function.comp_def] using h1
    have hne : (nhds (F (q, r)) ⊓ nhds a).NeBot := hcl_F.mono hFa
    exact eq_of_nhds_neBot hne
  have hcont_q : ∀ k bx, Continuous (fun p : ProcessSpace × ProcessSpace => p.1 k bx) := fun k bx =>
    (continuous_apply bx).comp ((continuous_apply k).comp continuous_fst)
  have hcont_r : ∀ k bx, Continuous (fun p : ProcessSpace × ProcessSpace => p.2 k bx) := fun k bx =>
    (continuous_apply bx).comp ((continuous_apply k).comp continuous_snd)
  -- Helper: `μPhi T → μ` as `T → ∞`
  have hμPhi_tendsto : Filter.Tendsto μPhi Filter.atTop (nhds μ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N0 1, fun T hT => ?_⟩
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hT_gt : 2 / ε < (T : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left _ _) hT)
    have h2T : 2 / (T : ℝ) < ε := by
      rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hε).mp hT_gt]
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hμPhi_diff hT1) h2T
  -- Prove exact prefix consistency and approximate flow balance for `qSeq T` and `rSeq T` (`T ≥ T_start`)!
  have hqr_props : ∀ T : ℕ, T_start ≤ T →
      (∀ k, ∑ bx : Bool × (Fin k → Bool), qSeq T k bx = 1) ∧
      (∀ k, ∑ bx : Bool × (Fin k → Bool), rSeq T k bx = 1) ∧
      (∀ k (bx : Bool × (Fin k → Bool)),
        (∑ bx' : Bool × (Fin (k + 1) → Bool),
          if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then qSeq T (k + 1) bx' else 0) = qSeq T k bx) ∧
      (∀ k (bx : Bool × (Fin k → Bool)),
        (∑ bx' : Bool × (Fin (k + 1) → Bool),
          if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then rSeq T (k + 1) bx' else 0) = rSeq T k bx) ∧
      (∀ k (hk : 2 ≤ k) (bs : Bool × (Fin (k - 1) → Bool)),
        |(∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              qSeq T k bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then qSeq T k bx else 0)| ≤ 6 / (μ * (T : ℝ))) ∧
      (∀ k (hk : 2 ≤ k) (bs : Bool × (Fin (k - 1) → Bool)),
        |(∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              rSeq T k bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then rSeq T k bx else 0)| ≤ 6 / ((1 - μ) * (T : ℝ))) ∧
      (∀ k bx, μPhi T * qSeq T k bx + (1 - μPhi T) * rSeq T k bx = P.toSpace k bx) := by
    intro T hT
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
    have ⟨hμlo, hμhi⟩ := hμPhi_in T hT
    have hμT_pos : 0 < μPhi T := by linarith
    have h1mμ_pos : 0 < 1 - μPhi T := by linarith
    -- Helper: for any weight `W : (Fin (T + m) → Bool) → ℝ` with shift error `|W(init) - W(tail)| ≤ 3/T`,
    -- the weighted sums satisfy exact consistency and `3/T` flow balance!
    have hW_cons : ∀ (W : (Fin (T + m) → Bool) → ℝ) (k : ℕ) (bx : Bool × (Fin k → Bool)),
        (∑ bx' : Bool × (Fin (k + 1) → Bool),
          if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then
            ∑ x_ext : Fin (k + 1 + T + m) → Bool,
              if vecPrefix x_ext (by omega : k + 1 ≤ k + 1 + T + m) = bx'.2 then
                (P.nu (k + 1 + T + m)).pmf (bx'.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ k + 1 + T + m))
              else 0
          else 0) =
        ∑ x_ext : Fin (k + T + m) → Bool,
          if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then
            (P.nu (k + T + m)).pmf (bx.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ k + T + m))
          else 0 := by
      intro W k bx
      trans (∑ x_ext : Fin (k + 1 + T + m) → Bool,
          if vecPrefix x_ext (by omega : k ≤ k + 1 + T + m) = bx.2 then
            (P.nu (k + 1 + T + m)).pmf (bx.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ k + 1 + T + m))
          else 0)
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single bx.1]
        · trans (∑ x_ext : Fin (k + 1 + T + m) → Bool, ∑ x' : Fin (k + 1) → Bool,
              if vecPrefix x' (Nat.le_succ k) = bx.2 then
                if vecPrefix x_ext (by omega : k + 1 ≤ k + 1 + T + m) = x' then
                  (P.nu (k + 1 + T + m)).pmf (bx.1, x_ext) * W (vecPrefix x_ext (by omega))
                else 0
              else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ => ?_
            by_cases h : vecPrefix x' (Nat.le_succ k) = bx.2 <;> simp [h, Prod.ext_iff]
          · refine Finset.sum_congr rfl fun x_ext _ => ?_
            rw [Finset.sum_eq_single (vecPrefix x_ext (by omega : k + 1 ≤ k + 1 + T + m))]
            · have hpp : vecPrefix (vecPrefix x_ext (by omega : k + 1 ≤ k + 1 + T + m)) (Nat.le_succ k) =
                  vecPrefix x_ext (by omega : k ≤ k + 1 + T + m) := by funext i; rfl
              simp [hpp]
            · intro x' _ hne; by_cases h : vecPrefix x' (Nat.le_succ k) = bx.2 <;> simp [h, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hne; apply Finset.sum_eq_zero; intro x' _
          have : (b, vecPrefix x' (Nat.le_succ k)) ≠ bx := fun h => hne (congrArg Prod.fst h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- Collapse last coordinate of `P.nu (k + 1 + T + m)` using `P.consistent (k + T + m)`!
        have hcons := P.consistent (k + T + m)
        -- Reindex `k + 1 + T + m = (k + T + m) + 1`
        have hcast : ∀ (a b : ℕ) (hab : a = b) (hka : k ≤ a) (hTa : T + m ≤ a) (hkb : k ≤ b) (hTb : T + m ≤ b),
            (∑ x_ext : Fin a → Bool,
              if vecPrefix x_ext hka = bx.2 then
                (P.nu a).pmf (bx.1, x_ext) * W (vecPrefix x_ext hTa)
              else 0) =
            (∑ x_ext : Fin b → Bool,
              if vecPrefix x_ext hkb = bx.2 then
                (P.nu b).pmf (bx.1, x_ext) * W (vecPrefix x_ext hTb)
              else 0) := by intro a b hab hka hTa hkb hTb; subst hab; rfl
        rw [hcast (k + 1 + T + m) ((k + T + m) + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
        trans (∑ bx0 : Bool × (Fin (k + T + m) → Bool),
            if bx0.1 = bx.1 ∧ vecPrefix bx0.2 (by omega : k ≤ k + T + m) = bx.2 then
              (P.nu (k + T + m)).pmf bx0 * W (vecPrefix bx0.2 (by omega : T + m ≤ k + T + m))
            else 0)
        · rw [← hcons]; unfold ProbDist.map; dsimp only
          trans (∑ bx' : Bool × (Fin (k + T + m + 1) → Bool), ∑ bx0 : Bool × (Fin (k + T + m) → Bool),
              if bx0.1 = bx.1 ∧ vecPrefix bx0.2 (by omega : k ≤ k + T + m) = bx.2 then
                if (bx'.1, vecPrefix bx'.2 (Nat.le_succ (k + T + m))) = bx0 then
                  (P.nu (k + T + m + 1)).pmf bx' * W (vecPrefix bx0.2 (by omega : T + m ≤ k + T + m))
                else 0
              else 0)
          · symm
            rw [Fintype.sum_prod_type, Finset.sum_eq_single bx.1]
            · refine Finset.sum_congr rfl fun x_ext _ => ?_
              rw [Finset.sum_eq_single (bx.1, vecPrefix x_ext (Nat.le_succ (k + T + m)))]
              · have hp1 : vecPrefix (vecPrefix x_ext (Nat.le_succ (k + T + m))) (by omega : k ≤ k + T + m) =
                    vecPrefix x_ext (by omega : k ≤ k + T + m + 1) := by funext i; rfl
                have hp2 : vecPrefix (vecPrefix x_ext (Nat.le_succ (k + T + m))) (by omega : T + m ≤ k + T + m) =
                    vecPrefix x_ext (by omega : T + m ≤ k + T + m + 1) := by funext i; rfl
                simp [hp1, hp2]
              · intro bx0 _ hne; by_cases h : bx0.1 = bx.1 ∧ vecPrefix bx0.2 (by omega) = bx.2 <;> simp [h, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b _ hne; apply Finset.sum_eq_zero; intro x_ext _
              apply Finset.sum_eq_zero; intro bx0 _
              split_ifs with h1 h2
              · exact absurd ((congrArg Prod.fst h2).trans h1.1) hne
              · rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun bx0 _ => ?_
            by_cases h : bx0.1 = bx.1 ∧ vecPrefix bx0.2 (by omega : k ≤ k + T + m) = bx.2
            · simp only [h, ↓reduceIte, Finset.sum_mul]
              exact Finset.sum_congr rfl fun bx' _ => by
                by_cases h2 : (bx'.1, vecPrefix bx'.2 (Nat.le_succ (k + T + m))) = bx0 <;> simp [h2]
            · simp [h]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single bx.1]
          · refine Finset.sum_congr rfl fun x_ext _ => by simp
          · intro b _ hne; apply Finset.sum_eq_zero; intro x_ext _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
    have hW_flow : ∀ (W : (Fin (T + m) → Bool) → ℝ),
        (∀ x : Fin (T + m + 1) → Bool,
          |W (vecPrefix x (Nat.le_succ (T + m))) - W (vecTail x)| ≤ 3 / (T : ℝ)) →
        ∀ (k : ℕ) (hk : 2 ≤ k) (bs : Bool × (Fin (k - 1) → Bool)),
        |(∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              (∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ k + T + m))
                else 0) *
                (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then
              ∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ k + T + m))
                else 0
            else 0)| ≤ 3 / (T : ℝ) := by
      intro W hW k hk bs
      -- Lift both sums to `k + T + m + 1` (using `P.consistent (k + T + m)` on the LHS)
      -- and apply `P.flowBalanced (k + T + m + 1)` to equate the shifted-weight LHS with the RHS!
      set M := k + T + m
      have hLHS_eq : (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              (∑ x_ext : Fin M → Bool,
                if vecPrefix x_ext (by omega : k ≤ M) = bx.2 then
                  (P.nu M).pmf (bx.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ M))
                else 0) *
                (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) =
          ∑ bxM : Bool × (Fin (M + 1) → Bool),
            if vecPrefix (vecTail bxM.2) (by omega : k - 1 ≤ M) = bs.2 then
              (P.nu (M + 1)).pmf bxM *
                (if bxM.1 = bxM.2 ⟨0, by omega⟩ then (if bxM.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2) *
                W (vecPrefix bxM.2 (by omega : T + m ≤ M + 1))
            else 0 := by
        -- First collapse `bx : Bool × (Fin k → Bool)` on LHS to `bxM0 : Bool × (Fin M → Bool)`, then lift to `M + 1` via `P.consistent M`!
        have hstep1 : (∑ bx : Bool × (Fin k → Bool),
              if vecTail bx.2 = bs.2 then
                (∑ x_ext : Fin M → Bool,
                  if vecPrefix x_ext (by omega : k ≤ M) = bx.2 then
                    (P.nu M).pmf (bx.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ M))
                  else 0) *
                  (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
              else 0) =
            ∑ bx0 : Bool × (Fin M → Bool),
              if vecTail (vecPrefix bx0.2 (by omega : k ≤ M)) = bs.2 then
                (P.nu M).pmf bx0 *
                  (if bx0.1 = bx0.2 ⟨0, by omega⟩ then (if bx0.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2) *
                  W (vecPrefix bx0.2 (by omega : T + m ≤ M))
              else 0 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => ?_
          trans (∑ x_ext : Fin M → Bool, ∑ xk : Fin k → Bool,
              if vecTail xk = bs.2 then
                if vecPrefix x_ext (by omega : k ≤ M) = xk then
                  (P.nu M).pmf (b, x_ext) * W (vecPrefix x_ext (by omega)) *
                    (if b = xk ⟨0, by omega⟩ then (if b = bs.1 then (1 : ℝ) else 0) else 1 / 2)
                else 0
              else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun xk _ => ?_
            by_cases h : vecTail xk = bs.2
            · simp only [h, ↓reduceIte, Finset.sum_mul]
              exact Finset.sum_congr rfl fun x_ext _ => by split_ifs <;> ring
            · simp [h]
          · refine Finset.sum_congr rfl fun x_ext _ => ?_
            rw [Finset.sum_eq_single (vecPrefix x_ext (by omega : k ≤ M))]
            · have h0 : vecPrefix x_ext (by omega : k ≤ M) ⟨0, by omega⟩ = x_ext ⟨0, by omega⟩ := rfl
              simp only [↓reduceIte, h0]; split_ifs <;> ring
            · intro xk _ hne; by_cases h : vecTail xk = bs.2 <;> simp [h, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hstep1, ← P.consistent M]; unfold ProbDist.map; dsimp only
        trans (∑ bxM : Bool × (Fin (M + 1) → Bool), ∑ bx0 : Bool × (Fin M → Bool),
            if vecTail (vecPrefix bx0.2 (by omega : k ≤ M)) = bs.2 then
              if (bxM.1, vecPrefix bxM.2 (Nat.le_succ M)) = bx0 then
                (P.nu (M + 1)).pmf bxM *
                  (if bx0.1 = bx0.2 ⟨0, by omega⟩ then (if bx0.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2) *
                  W (vecPrefix bx0.2 (by omega : T + m ≤ M))
              else 0
            else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bx0 _ => ?_
          by_cases h : vecTail (vecPrefix bx0.2 (by omega : k ≤ M)) = bs.2
          · simp only [h, ↓reduceIte, Finset.sum_mul]
            exact Finset.sum_congr rfl fun bxM _ => by split_ifs <;> ring
          · simp [h]
        · refine Finset.sum_congr rfl fun bxM _ => ?_
          rw [Finset.sum_eq_single (bxM.1, vecPrefix bxM.2 (Nat.le_succ M))]
          · dsimp only
            have ht : vecTail (vecPrefix (vecPrefix bxM.2 (Nat.le_succ M)) (by omega : k ≤ M)) =
                vecPrefix (vecTail bxM.2) (by omega : k - 1 ≤ M) := by
              funext i; unfold vecTail vecPrefix; congr 1
            have hp : vecPrefix (vecPrefix bxM.2 (Nat.le_succ M)) (by omega : T + m ≤ M) =
                vecPrefix bxM.2 (by omega : T + m ≤ M + 1) := by funext i; rfl
            simp only [ht, hp, ↓reduceIte]; rfl
          · intro bx0 _ hne; by_cases h : vecTail (vecPrefix bx0.2 (by omega)) = bs.2 <;> simp [h, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      -- Now compute RHS in terms of `P.nu (M + 1)` via `P.flowBalanced (M + 1)`!
      have hRHS_eq : (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then
              ∑ x_ext : Fin M → Bool,
                if vecPrefix x_ext (by omega : k ≤ M) = bx.2 then
                  (P.nu M).pmf (bx.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ M))
                else 0
            else 0) =
          ∑ bxM : Bool × (Fin (M + 1) → Bool),
            if vecPrefix (vecTail bxM.2) (by omega : k - 1 ≤ M) = bs.2 then
              (P.nu (M + 1)).pmf bxM *
                (if bxM.1 = bxM.2 ⟨0, by omega⟩ then (if bxM.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2) *
                W (vecPrefix (vecTail bxM.2) (by omega : T + m ≤ M))
            else 0 := by
        -- First collapse `bx` to `x_ext : Fin M → Bool`, then replace `(P.nu M).pmf (bs.1, x_ext)` by `flowOut (P.nu (M + 1)) (bs.1, x_ext)`!
        have hstep1 : (∑ bx : Bool × (Fin k → Bool),
              if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then
                ∑ x_ext : Fin M → Bool,
                  if vecPrefix x_ext (by omega : k ≤ M) = bx.2 then
                    (P.nu M).pmf (bx.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ M))
                  else 0
              else 0) =
            ∑ x_ext : Fin M → Bool,
              if vecPrefix x_ext (by omega : k - 1 ≤ M) = bs.2 then
                (P.nu M).pmf (bs.1, x_ext) * W (vecPrefix x_ext (by omega : T + m ≤ M))
              else 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single bs.1]
          · trans (∑ x_ext : Fin M → Bool, ∑ xk : Fin k → Bool,
                if vecInit xk = bs.2 then
                  if vecPrefix x_ext (by omega : k ≤ M) = xk then
                    (P.nu M).pmf (bs.1, x_ext) * W (vecPrefix x_ext (by omega))
                  else 0
                else 0)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun xk _ => by by_cases h : vecInit xk = bs.2 <;> simp [h]
            · refine Finset.sum_congr rfl fun x_ext _ => ?_
              rw [Finset.sum_eq_single (vecPrefix x_ext (by omega : k ≤ M))]
              · have hi : vecInit (vecPrefix x_ext (by omega : k ≤ M)) = vecPrefix x_ext (by omega : k - 1 ≤ M) := by
                  funext i; rfl
                simp [hi]
              · intro xk _ hne; by_cases h : vecInit xk = bs.2 <;> simp [h, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hne; apply Finset.sum_eq_zero; intro xk _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        -- For every `x_ext : Fin M → Bool`, `(P.nu M).pmf (bs.1, x_ext) = flowOut (P.nu (M + 1)) (bs.1, x_ext)`!
        have hfb_M : ∀ x_ext : Fin M → Bool,
            (P.nu M).pmf (bs.1, x_ext) =
              ∑ bxM : Bool × (Fin (M + 1) → Bool),
                if vecTail bxM.2 = x_ext then
                  (P.nu (M + 1)).pmf bxM *
                    (if bxM.1 = bxM.2 ⟨0, by omega⟩ then (if bxM.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
                else 0 := by
          intro x_ext
          have hfb := P.flowBalanced (M + 1) (by omega) (bs.1, x_ext)
          change (P.nu M).pmf (bs.1, x_ext) = flowOut (by omega : 1 ≤ M + 1) (P.nu (M + 1)) (bs.1, x_ext)
          rw [hfb, ← P.consistent M]
          unfold flowIn ProbDist.map; dsimp only
          refine Finset.sum_congr rfl fun bxM _ => ?_
          have heq : (bxM.1 = bs.1 ∧ vecInit bxM.2 = x_ext) ↔ (bxM.1, vecPrefix bxM.2 (Nat.le_succ M)) = (bs.1, x_ext) := by
            have : vecInit bxM.2 = vecPrefix bxM.2 (Nat.le_succ M) := funext fun _ => rfl
            rw [this, Prod.ext_iff]
          by_cases h : bxM.1 = bs.1 ∧ vecInit bxM.2 = x_ext
          · rw [if_pos h, if_pos (heq.mp h)]
          · rw [if_neg h, if_neg (mt heq.mpr h)]
        rw [hstep1]
        simp_rw [hfb_M]
        trans (∑ bxM : Bool × (Fin (M + 1) → Bool), ∑ x_ext : Fin M → Bool,
            if vecPrefix x_ext (by omega : k - 1 ≤ M) = bs.2 then
              if vecTail bxM.2 = x_ext then
                (P.nu (M + 1)).pmf bxM *
                  (if bxM.1 = bxM.2 ⟨0, by omega⟩ then (if bxM.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2) *
                  W (vecPrefix x_ext (by omega : T + m ≤ M))
              else 0
            else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x_ext _ => ?_
          by_cases h : vecPrefix x_ext (by omega : k - 1 ≤ M) = bs.2
          · simp only [h, ↓reduceIte, Finset.sum_mul]
            exact Finset.sum_congr rfl fun bxM _ => by split_ifs <;> ring
          · simp [h]
        · refine Finset.sum_congr rfl fun bxM _ => ?_
          refine (Finset.sum_eq_single (vecTail bxM.2 : Fin M → Bool) ?_ ?_).trans ?_
          · intro x_ext _ hne; by_cases h : vecPrefix x_ext (by omega) = bs.2 <;> simp [h, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
          · simp
      rw [hLHS_eq, hRHS_eq, ← Finset.sum_sub_distrib]
      calc |∑ bxM : Bool × (Fin (M + 1) → Bool), _|
          ≤ ∑ bxM : Bool × (Fin (M + 1) → Bool), |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ bxM : Bool × (Fin (M + 1) → Bool), (P.nu (M + 1)).pmf bxM * (3 / (T : ℝ)) := by
            refine Finset.sum_le_sum fun bxM _ => ?_
            by_cases h : vecPrefix (vecTail bxM.2) (by omega : k - 1 ≤ M) = bs.2
            · simp only [h, ↓reduceIte, ← mul_sub, abs_mul]
              have hPnn : 0 ≤ (P.nu (M + 1)).pmf bxM := (P.nu _).nonneg bxM
              have hKnn : 0 ≤ (if bxM.1 = bxM.2 ⟨0, by omega⟩ then (if bxM.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2) := by
                split_ifs <;> norm_num
              have hKle : (if bxM.1 = bxM.2 ⟨0, by omega⟩ then (if bxM.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2) ≤ 1 := by
                split_ifs <;> norm_num
              rw [abs_of_nonneg hPnn, abs_of_nonneg hKnn]
              have hW_b := hW (vecPrefix bxM.2 (by omega : T + m + 1 ≤ M + 1))
              have hp1 : vecPrefix (vecPrefix bxM.2 (by omega : T + m + 1 ≤ M + 1)) (Nat.le_succ (T + m)) =
                  vecPrefix bxM.2 (by omega : T + m ≤ M + 1) := by funext i; rfl
              have hp2 : vecTail (vecPrefix bxM.2 (by omega : T + m + 1 ≤ M + 1)) =
                  vecPrefix (vecTail bxM.2) (by omega : T + m ≤ M) := by
                funext i; unfold vecTail vecPrefix; congr 1
              rw [hp1, hp2] at hW_b
              calc (P.nu (M + 1)).pmf bxM * (if bxM.1 = bxM.2 ⟨0, by omega⟩ then (if bxM.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2) *
                    |W (vecPrefix bxM.2 (by omega)) - W (vecPrefix (vecTail bxM.2) (by omega))|
                  ≤ (P.nu (M + 1)).pmf bxM * 1 * (3 / (T : ℝ)) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_left hKle hPnn) hW_b (abs_nonneg _) (by positivity)
                _ = (P.nu (M + 1)).pmf bxM * (3 / (T : ℝ)) := by ring
            · simp only [h, ↓reduceIte, sub_self, abs_zero]
              exact mul_nonneg ((P.nu _).nonneg bxM) (by positivity)
        _ = 3 / (T : ℝ) := by rw [← Finset.sum_mul, (P.nu _).sum_one, one_mul]
    -- Assemble all 7 properties of `(qSeq T, rSeq T)`!
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; simp only [qSeq, if_pos hT, ← Finset.mul_sum]
      have h1 := (hqr_cube T).1
      -- reuse `hsum_q` directly via `hW_cons`? Even simpler: sum over `bx` = `μPhi T`!
      have htot : (∑ bx : Bool × (Fin k → Bool), ∑ x_ext : Fin (k + T + m) → Bool,
          if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then
            (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m))
          else 0) = μPhi T := by
        rw [Fintype.sum_prod_type]
        trans (∑ b : Bool, ∑ x_ext : Fin (k + T + m) → Bool,
            (P.nu (k + T + m)).pmf (b, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m)))
        · refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x_ext _ => ?_
          rw [Finset.sum_eq_single (vecPrefix x_ext (by omega))]
          · simp
          · intro xk _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · trans (∑ bx : Bool × (Fin (k + T + m) → Bool),
              (P.nu (k + T + m)).pmf bx * phiFreq m w T (vecPrefix bx.2 (by omega : T + m ≤ k + T + m)))
          · exact (Fintype.sum_prod_type (fun bx : Bool × (Fin (k + T + m) → Bool) =>
              (P.nu (k + T + m)).pmf bx * phiFreq m w T (vecPrefix bx.2 (by omega : T + m ≤ k + T + m)))).symm
          · have hcons := P.consistent_le (show T + m ≤ k + T + m by omega)
            unfold μPhi; rw [← hcons]; unfold ProbDist.map; dsimp only
            trans (∑ bx : Bool × (Fin (k + T + m) → Bool), ∑ bx' : Bool × (Fin (T + m) → Bool),
                if (bx.1, vecPrefix bx.2 (by omega)) = bx' then (P.nu (k + T + m)).pmf bx * phiFreq m w T bx'.2 else 0)
            · refine Finset.sum_congr rfl fun bx _ => ?_
              rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 (by omega))]
              · simp
              · intro bx' _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bx' _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
      rw [htot]; field_simp [ne_of_gt hμT_pos]
    · intro k; simp only [rSeq, if_pos hT, ← Finset.mul_sum]
      have htot : (∑ bx : Bool × (Fin k → Bool), ∑ x_ext : Fin (k + T + m) → Bool,
          if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then
            (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m)))
          else 0) = 1 - μPhi T := by
        rw [Fintype.sum_prod_type]
        trans (∑ b : Bool, ∑ x_ext : Fin (k + T + m) → Bool,
            (P.nu (k + T + m)).pmf (b, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega : T + m ≤ k + T + m))))
        · refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x_ext _ => ?_
          rw [Finset.sum_eq_single (vecPrefix x_ext (by omega))]
          · simp
          · intro xk _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · trans (∑ bx : Bool × (Fin (k + T + m) → Bool),
              (P.nu (k + T + m)).pmf bx * (1 - phiFreq m w T (vecPrefix bx.2 (by omega : T + m ≤ k + T + m))))
          · rw [Fintype.sum_prod_type]
          · have hcons := P.consistent_le (show T + m ≤ k + T + m by omega)
            have h2 : (∑ bx : Bool × (Fin (k + T + m) → Bool), (P.nu (k + T + m)).pmf bx *
                phiFreq m w T (vecPrefix bx.2 (by omega : T + m ≤ k + T + m))) = μPhi T := by
              unfold μPhi; rw [← hcons]; unfold ProbDist.map; dsimp only
              trans (∑ bx : Bool × (Fin (k + T + m) → Bool), ∑ bx' : Bool × (Fin (T + m) → Bool),
                  if (bx.1, vecPrefix bx.2 (by omega)) = bx' then (P.nu (k + T + m)).pmf bx * phiFreq m w T bx'.2 else 0)
              · refine Finset.sum_congr rfl fun bx _ => ?_
                rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 (by omega))]
                · simp
                · intro bx' _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun bx' _ => ?_
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; linarith [(P.nu (k + T + m)).sum_one]
      rw [htot]; field_simp [ne_of_gt h1mμ_pos]
    · intro k bx
      simp only [qSeq, if_pos hT]
      have hfac : (∑ bx' : Bool × (Fin (k + 1) → Bool),
          if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then
            1 / μPhi T * ∑ x_ext : Fin (k + 1 + T + m) → Bool,
              if vecPrefix x_ext (by omega) = bx'.2 then
                (P.nu (k + 1 + T + m)).pmf (bx'.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega))
              else 0
          else 0) =
          1 / μPhi T * ∑ bx' : Bool × (Fin (k + 1) → Bool),
            if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then
              ∑ x_ext : Fin (k + 1 + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx'.2 then
                  (P.nu (k + 1 + T + m)).pmf (bx'.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega))
                else 0
            else 0 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hfac, hW_cons (phiFreq m w T) k bx]
    · intro k bx
      simp only [rSeq, if_pos hT]
      have hfac : (∑ bx' : Bool × (Fin (k + 1) → Bool),
          if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then
            1 / (1 - μPhi T) * ∑ x_ext : Fin (k + 1 + T + m) → Bool,
              if vecPrefix x_ext (by omega) = bx'.2 then
                (P.nu (k + 1 + T + m)).pmf (bx'.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega)))
              else 0
          else 0) =
          1 / (1 - μPhi T) * ∑ bx' : Bool × (Fin (k + 1) → Bool),
            if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then
              ∑ x_ext : Fin (k + 1 + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx'.2 then
                  (P.nu (k + 1 + T + m)).pmf (bx'.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega)))
                else 0
            else 0 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hfac, hW_cons (fun x => 1 - phiFreq m w T x) k bx]
    · intro k hk bs
      simp only [qSeq, if_pos hT]
      have hfac : (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              (1 / μPhi T * ∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega))
                else 0) *
                (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then
              1 / μPhi T * ∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega))
                else 0
            else 0) =
          (1 / μPhi T) * ((∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              (∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega))
                else 0) *
                (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then
              ∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega))
                else 0
            else 0)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]; congr 1 <;>
          refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
      rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < 1 / μPhi T)]
      have hW := hW_flow (phiFreq m w T) (fun x => phiFreq_shift_le m w hT1 x) k hk bs
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
      calc (1 / μPhi T) * |_| ≤ (1 / μPhi T) * (3 / (T : ℝ)) := mul_le_mul_of_nonneg_left hW (by positivity)
        _ ≤ (1 / (μ / 2)) * (3 / (T : ℝ)) := by gcongr
        _ = 6 / (μ * (T : ℝ)) := by field_simp [ne_of_gt hμ_pos, ne_of_gt hT_pos]; ring
    · intro k hk bs
      simp only [rSeq, if_pos hT]
      have hfac : (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              (1 / (1 - μPhi T) * ∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega)))
                else 0) *
                (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then
              1 / (1 - μPhi T) * ∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega)))
                else 0
            else 0) =
          (1 / (1 - μPhi T)) * ((∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              (∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega)))
                else 0) *
                (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then
              ∑ x_ext : Fin (k + T + m) → Bool,
                if vecPrefix x_ext (by omega) = bx.2 then
                  (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega)))
                else 0
            else 0)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]; congr 1 <;>
          refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
      rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 - μPhi T))]
      have hW := hW_flow (fun x => 1 - phiFreq m w T x) (fun x => by
        have := phiFreq_shift_le m w hT1 x
        have heq : (1 - phiFreq m w T (vecPrefix x (Nat.le_succ (T + m)))) - (1 - phiFreq m w T (vecTail x)) =
            -(phiFreq m w T (vecPrefix x (Nat.le_succ (T + m))) - phiFreq m w T (vecTail x)) := by ring
        rw [heq, abs_neg]; exact this) k hk bs
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
      have h1mμ_half : (1 - μ) / 2 ≤ 1 - μPhi T := by linarith
      calc (1 / (1 - μPhi T)) * |_| ≤ (1 / (1 - μPhi T)) * (3 / (T : ℝ)) := mul_le_mul_of_nonneg_left hW (by positivity)
        _ ≤ (1 / ((1 - μ) / 2)) * (3 / (T : ℝ)) := by gcongr
        _ = 6 / ((1 - μ) * (T : ℝ)) := by field_simp [ne_of_gt (show 0 < 1 - μ by linarith), ne_of_gt hT_pos]; ring
    · intro k bx
      simp only [qSeq, rSeq, if_pos hT]
      have h1 : μPhi T * (1 / μPhi T * ∑ x_ext : Fin (k + T + m) → Bool,
            if vecPrefix x_ext (by omega) = bx.2 then
              (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega))
            else 0) =
          ∑ x_ext : Fin (k + T + m) → Bool,
            if vecPrefix x_ext (by omega) = bx.2 then
              (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega))
            else 0 := by field_simp [ne_of_gt hμT_pos]
      have h2 : (1 - μPhi T) * (1 / (1 - μPhi T) * ∑ x_ext : Fin (k + T + m) → Bool,
            if vecPrefix x_ext (by omega) = bx.2 then
              (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega)))
            else 0) =
          ∑ x_ext : Fin (k + T + m) → Bool,
            if vecPrefix x_ext (by omega) = bx.2 then
              (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega)))
            else 0 := by field_simp [ne_of_gt h1mμ_pos]
      rw [h1, h2, ← Finset.sum_add_distrib]
      have hsum : (∑ x_ext : Fin (k + T + m) → Bool,
            ((if vecPrefix x_ext (by omega) = bx.2 then
                (P.nu (k + T + m)).pmf (bx.1, x_ext) * phiFreq m w T (vecPrefix x_ext (by omega))
              else 0) +
             (if vecPrefix x_ext (by omega) = bx.2 then
                (P.nu (k + T + m)).pmf (bx.1, x_ext) * (1 - phiFreq m w T (vecPrefix x_ext (by omega)))
              else 0))) =
          ∑ x_ext : Fin (k + T + m) → Bool,
            if vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 then (P.nu (k + T + m)).pmf (bx.1, x_ext) else 0 := by
        refine Finset.sum_congr rfl fun x_ext _ => by split_ifs <;> ring
      rw [hsum]
      have hcons := congrArg (fun Q => Q.pmf bx) (P.consistent_le (show k ≤ k + T + m by omega))
      change _ = (P.nu k).pmf bx
      rw [← hcons]; unfold ProbDist.map; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_eq_single bx.1]
      · refine Finset.sum_congr rfl fun x_ext _ => ?_
        by_cases h : vecPrefix x_ext (by omega : k ≤ k + T + m) = bx.2 <;> simp [h, Prod.ext_iff]
      · intro b _ hne; apply Finset.sum_eq_zero; intro x_ext _
        have : (b, vecPrefix x_ext (by omega : k ≤ k + T + m)) ≠ bx := fun h => hne (congrArg Prod.fst h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Deduce `q ∈ stationarySet`, `r ∈ stationarySet`, and `μ • q + (1 - μ) • r = P.toSpace`!
  have hq_stat : q ∈ stationarySet := by
    refine ⟨fun k bx => (hq_cube k (Set.mem_univ k) bx (Set.mem_univ bx)).1, ?_, ?_, ?_⟩
    · intro k
      exact hlim_coord (fun p => ∑ bx, p.1 k bx)
        (continuous_finset_sum_me _ fun bx _ => hcont_q k bx) 1
        (tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop T_start).mono fun T hT => ((hqr_props T hT).1 k).symm))
    · intro k bx
      have hzero : (∑ bx' : Bool × (Fin (k + 1) → Bool),
          if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then q (k + 1) bx' else 0) - q k bx = 0 :=
        hlim_coord (fun p => (∑ bx' : Bool × (Fin (k + 1) → Bool),
            if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then p.1 (k + 1) bx' else 0) - p.1 k bx)
          ((continuous_finset_sum_me _ fun bx' _ => by
            by_cases h : (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx
            · simp only [h, ↓reduceIte]; exact hcont_q (k + 1) bx'
            · simp only [h, ↓reduceIte]; exact continuous_const).sub (hcont_q k bx))
          0
          (tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop T_start).mono fun T hT => by
            have := (hqr_props T hT).2.2.1 k bx; linarith))
      linarith
    · intro k hk bs
      have hzero : (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              q k bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool), if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then q k bx else 0) = 0 := by
        apply hlim_coord (fun p => (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              p.1 k bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool), if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then p.1 k bx else 0))
        · exact (continuous_finset_sum_me _ fun bx _ => by
            by_cases h : vecTail bx.2 = bs.2
            · simp only [h, ↓reduceIte]; exact (hcont_q k bx).mul continuous_const
            · simp only [h, ↓reduceIte]; exact continuous_const).sub
            (continuous_finset_sum_me _ fun bx _ => by
              by_cases h : bx.1 = bs.1 ∧ vecInit bx.2 = bs.2
              · simp only [h, ↓reduceIte]; exact hcont_q k bx
              · simp only [h, ↓reduceIte]; exact continuous_const)
        · rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N0, hN0⟩ := exists_nat_gt (6 / (μ * ε))
          refine ⟨max (max N0 T_start) 1, fun T hT => ?_⟩
          have hT_st : T_start ≤ T := le_trans (le_max_right N0 T_start) (le_trans (le_max_left _ _) hT)
          have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
          have hT_gt : 6 / (μ * ε) < (T : ℝ) :=
            lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left N0 T_start) (le_trans (le_max_left _ _) hT))
          have h6 : 6 / (μ * (T : ℝ)) < ε := by
            rw [div_lt_iff₀ (mul_pos hμ_pos hT_pos)]
            have := (div_lt_iff₀ (mul_pos hμ_pos hε)).mp hT_gt
            linarith
          rw [Real.dist_eq, sub_zero]
          exact lt_of_le_of_lt ((hqr_props T hT_st).2.2.2.2.1 k hk bs) h6
      linarith
  have hr_stat : r ∈ stationarySet := by
    refine ⟨fun k bx => (hr_cube k (Set.mem_univ k) bx (Set.mem_univ bx)).1, ?_, ?_, ?_⟩
    · intro k
      exact hlim_coord (fun p => ∑ bx, p.2 k bx)
        (continuous_finset_sum_me _ fun bx _ => hcont_r k bx) 1
        (tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop T_start).mono fun T hT => ((hqr_props T hT).2.1 k).symm))
    · intro k bx
      have hzero : (∑ bx' : Bool × (Fin (k + 1) → Bool),
          if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then r (k + 1) bx' else 0) - r k bx = 0 :=
        hlim_coord (fun p => (∑ bx' : Bool × (Fin (k + 1) → Bool),
            if (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx then p.2 (k + 1) bx' else 0) - p.2 k bx)
          ((continuous_finset_sum_me _ fun bx' _ => by
            by_cases h : (bx'.1, vecPrefix bx'.2 (Nat.le_succ k)) = bx
            · simp only [h, ↓reduceIte]; exact hcont_r (k + 1) bx'
            · simp only [h, ↓reduceIte]; exact continuous_const).sub (hcont_r k bx))
          0
          (tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop T_start).mono fun T hT => by
            have := (hqr_props T hT).2.2.2.1 k bx; linarith))
      linarith
    · intro k hk bs
      have hzero : (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              r k bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool), if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then r k bx else 0) = 0 := by
        apply hlim_coord (fun p => (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = bs.2 then
              p.2 k bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else 1 / 2)
            else 0) -
          (∑ bx : Bool × (Fin k → Bool), if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then p.2 k bx else 0))
        · exact (continuous_finset_sum_me _ fun bx _ => by
            by_cases h : vecTail bx.2 = bs.2
            · simp only [h, ↓reduceIte]; exact (hcont_r k bx).mul continuous_const
            · simp only [h, ↓reduceIte]; exact continuous_const).sub
            (continuous_finset_sum_me _ fun bx _ => by
              by_cases h : bx.1 = bs.1 ∧ vecInit bx.2 = bs.2
              · simp only [h, ↓reduceIte]; exact hcont_r k bx
              · simp only [h, ↓reduceIte]; exact continuous_const)
        · rw [Metric.tendsto_atTop]; intro ε hε
          have h1mμ_pos : 0 < 1 - μ := by linarith
          obtain ⟨N0, hN0⟩ := exists_nat_gt (6 / ((1 - μ) * ε))
          refine ⟨max (max N0 T_start) 1, fun T hT => ?_⟩
          have hT_st : T_start ≤ T := le_trans (le_max_right N0 T_start) (le_trans (le_max_left _ _) hT)
          have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
          have hT_gt : 6 / ((1 - μ) * ε) < (T : ℝ) :=
            lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left N0 T_start) (le_trans (le_max_left _ _) hT))
          have h6 : 6 / ((1 - μ) * (T : ℝ)) < ε := by
            rw [div_lt_iff₀ (mul_pos h1mμ_pos hT_pos)]
            have := (div_lt_iff₀ (mul_pos h1mμ_pos hε)).mp hT_gt
            linarith
          rw [Real.dist_eq, sub_zero]
          exact lt_of_le_of_lt ((hqr_props T hT_st).2.2.2.2.2.1 k hk bs) h6
      linarith
  have hconv_eq : μ • q + (1 - μ) • r = P.toSpace := by
    funext k bx
    change μ * q k bx + (1 - μ) * r k bx = P.toSpace k bx
    apply hlim_coord (fun p => μ * p.1 k bx + (1 - μ) * p.2 k bx)
      ((continuous_const.mul (hcont_q k bx)).add (continuous_const.mul (hcont_r k bx)))
      (P.toSpace k bx)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (4 / ε)
    refine ⟨max (max N0 T_start) 1, fun T hT => ?_⟩
    have hT_st : T_start ≤ T := le_trans (le_max_right N0 T_start) (le_trans (le_max_left _ _) hT)
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have h4T : 4 / (T : ℝ) < ε := by
      have hgt : 4 / ε < (T : ℝ) :=
        lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left N0 T_start) (le_trans (le_max_left _ _) hT))
      rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hε).mp hgt]
    have hcomb := (hqr_props T hT_st).2.2.2.2.2.2 k bx
    have hdiff : (μ * qSeq T k bx + (1 - μ) * rSeq T k bx) - P.toSpace k bx =
        (μ - μPhi T) * (qSeq T k bx - rSeq T k bx) := by rw [← hcomb]; ring
    rw [Real.dist_eq, hdiff, abs_mul]
    have hqr_b : |qSeq T k bx - rSeq T k bx| ≤ 1 := by
      have hq := (hqr_cube T).1 k (Set.mem_univ k) bx (Set.mem_univ bx)
      have hr := (hqr_cube T).2 k (Set.mem_univ k) bx (Set.mem_univ bx)
      rw [abs_le]; constructor <;> linarith [hq.1, hq.2, hr.1, hr.2]
    have hμd : |μ - μPhi T| ≤ 2 / (T : ℝ) := by rw [abs_sub_comm]; exact hμPhi_diff hT1
    have h2T_pos : (0 : ℝ) < 2 / (T : ℝ) := by positivity
    have h42 : 4 / (T : ℝ) = 2 * (2 / (T : ℝ)) := by ring
    calc |μ - μPhi T| * |qSeq T k bx - rSeq T k bx| ≤ (2 / (T : ℝ)) * 1 :=
          mul_le_mul hμd hqr_b (abs_nonneg _) (by positivity)
      _ < ε := by linarith
  -- By extremality of `P.toSpace`, `q = P.toSpace`!
  have hq_eq_P : q = P.toSpace := by
    have hmem : P.toSpace ∈ openSegment ℝ q r :=
      ⟨μ, 1 - μ, hμ_pos, by linarith, by ring, hconv_eq⟩
    exact hext.2 hq_stat hr_stat hmem
  -- Step 3: Evaluate `G (f, _) = E_f[phiFreq_{T₁}]`! At `(q, r)`, `G(q, r) = μPhi T₁`.
  -- Extract a large `T₂ ≥ max T_start T₁` with `|G (qSeq T₂, rSeq T₂) - μPhi T₁| < L / 10`!
  let G : ProcessSpace × ProcessSpace → ℝ := fun p =>
    ∑ bx : Bool × (Fin (T₁ + m) → Bool), p.1 (T₁ + m) bx * phiFreq m w T₁ bx.2
  have hG_cont : Continuous G :=
    continuous_finset_sum_me _ fun bx _ => (hcont_q (T₁ + m) bx).mul continuous_const
  have hGq : G (q, r) = μPhi T₁ := by simp [G, hq_eq_P, μPhi, StationaryJointProcess.toSpace]
  have hcl_G : ClusterPt (μPhi T₁) (Filter.map (fun T => G (qSeq T, rSeq T)) Filter.atTop) := by
    rw [← hGq]
    have h1 := hclust.map hG_cont.continuousAt tendsto_map
    simpa [Filter.map_map, Function.comp_def] using h1
  have hmem_ball : Metric.ball (μPhi T₁) (L / 10) ∈ nhds (μPhi T₁) := Metric.ball_mem_nhds _ (by positivity)
  have hmem_tail : (fun T => G (qSeq T, rSeq T)) '' Set.Ici (max T_start T₁) ∈
      Filter.map (fun T => G (qSeq T, rSeq T)) Filter.atTop :=
    Filter.image_mem_map (Filter.Ici_mem_atTop _)
  have hnonempty : (Metric.ball (μPhi T₁) (L / 10) ∩
      (fun T => G (qSeq T, rSeq T)) '' Set.Ici (max T_start T₁)).Nonempty :=
    hcl_G.nonempty_of_mem (Filter.inter_mem (Filter.mem_inf_of_left hmem_ball) (Filter.mem_inf_of_right hmem_tail))
  obtain ⟨_, hball, T₂, hT₂_ge, hG_eq⟩ := hnonempty
  have hG_close : |G (qSeq T₂, rSeq T₂) - μPhi T₁| < L / 10 := by
    rw [← hG_eq] at hball; simpa [Real.dist_eq] using hball
  have hT₂_st : T_start ≤ T₂ := le_trans (le_max_left _ _) hT₂_ge
  have hT₁_le_T₂ : T₁ ≤ T₂ := le_trans (le_max_right _ _) hT₂_ge
  have hT₂1 : 1 ≤ T₂ := le_trans hT₁1 hT₁_le_T₂
  have hvT₂ : empFreqVar P m w T₂ < L + L / 100 :=
    hT_v T₂ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT₁_le_T₂)
  -- Compute `E_P[(phiFreq_{T₁}(prefix) - μPhi T₁) * (phiFreq_{T₂} - μPhi T₂)] = μPhi T₂ * (G (qSeq T₂, rSeq T₂) - μPhi T₁)`!
  have hcov_phi : (∑ bx : Bool × (Fin (T₂ + m) → Bool), (P.nu (T₂ + m)).pmf bx *
        ((phiFreq m w T₁ (vecPrefix bx.2 (by omega : T₁ + m ≤ T₂ + m)) - μPhi T₁) *
          (phiFreq m w T₂ bx.2 - μPhi T₂))) =
      μPhi T₂ * (G (qSeq T₂, rSeq T₂) - μPhi T₁) := by
    -- Expand `G (qSeq T₂, rSeq T₂)` using `P.consistent_le`!
    have hGq2 : μPhi T₂ * G (qSeq T₂, rSeq T₂) =
        ∑ bx : Bool × (Fin (T₂ + m) → Bool), (P.nu (T₂ + m)).pmf bx *
          (phiFreq m w T₁ (vecPrefix bx.2 (by omega : T₁ + m ≤ T₂ + m)) * phiFreq m w T₂ bx.2) := by
      have ⟨hμlo, _⟩ := hμPhi_in T₂ hT₂_st
      have hμT₂_pos : 0 < μPhi T₂ := by linarith
      unfold G; simp only [qSeq, if_pos hT₂_st]
      rw [Finset.mul_sum]
      have h1 : (∑ bx : Bool × (Fin (T₁ + m) → Bool),
          μPhi T₂ * ((1 / μPhi T₂ * ∑ x_ext : Fin (T₁ + m + T₂ + m) → Bool,
            if vecPrefix x_ext (by omega : T₁ + m ≤ T₁ + m + T₂ + m) = bx.2 then
              (P.nu (T₁ + m + T₂ + m)).pmf (bx.1, x_ext) * phiFreq m w T₂ (vecPrefix x_ext (by omega : T₂ + m ≤ T₁ + m + T₂ + m))
            else 0) * phiFreq m w T₁ bx.2)) =
          ∑ bx : Bool × (Fin (T₁ + m + T₂ + m) → Bool),
            (P.nu (T₁ + m + T₂ + m)).pmf bx *
              (phiFreq m w T₁ (vecPrefix bx.2 (by omega : T₁ + m ≤ T₁ + m + T₂ + m)) *
                phiFreq m w T₂ (vecPrefix bx.2 (by omega : T₂ + m ≤ T₁ + m + T₂ + m))) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        trans (∑ x_ext : Fin (T₁ + m + T₂ + m) → Bool, ∑ x1 : Fin (T₁ + m) → Bool,
            if vecPrefix x_ext (by omega : T₁ + m ≤ T₁ + m + T₂ + m) = x1 then
              (P.nu (T₁ + m + T₂ + m)).pmf (b, x_ext) *
                (phiFreq m w T₁ x1 * phiFreq m w T₂ (vecPrefix x_ext (by omega : T₂ + m ≤ T₁ + m + T₂ + m)))
            else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x1 _ => ?_
          have hcancel : μPhi T₂ * (1 / μPhi T₂ * (∑ x_ext : Fin (T₁ + m + T₂ + m) → Bool,
              if vecPrefix x_ext (by omega) = x1 then
                (P.nu (T₁ + m + T₂ + m)).pmf (b, x_ext) * phiFreq m w T₂ (vecPrefix x_ext (by omega))
              else 0) * phiFreq m w T₁ x1) =
              (∑ x_ext : Fin (T₁ + m + T₂ + m) → Bool,
                if vecPrefix x_ext (by omega) = x1 then
                  (P.nu (T₁ + m + T₂ + m)).pmf (b, x_ext) * phiFreq m w T₂ (vecPrefix x_ext (by omega))
                else 0) * phiFreq m w T₁ x1 := by field_simp [ne_of_gt hμT₂_pos]
          rw [hcancel, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x_ext _ => by split_ifs <;> ring
        · refine Finset.sum_congr rfl fun x_ext _ => ?_
          rw [Finset.sum_eq_single (vecPrefix x_ext (by omega : T₁ + m ≤ T₁ + m + T₂ + m))]
          · simp
          · intro x1 _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      have hcons := P.consistent_le (show T₂ + m ≤ T₁ + m + T₂ + m by omega)
      rw [← hcons]; unfold ProbDist.map; dsimp only
      trans (∑ bx : Bool × (Fin (T₁ + m + T₂ + m) → Bool), ∑ bx2 : Bool × (Fin (T₂ + m) → Bool),
          if (bx.1, vecPrefix bx.2 (by omega : T₂ + m ≤ T₁ + m + T₂ + m)) = bx2 then
            (P.nu (T₁ + m + T₂ + m)).pmf bx * (phiFreq m w T₁ (vecPrefix bx2.2 (by omega : T₁ + m ≤ T₂ + m)) * phiFreq m w T₂ bx2.2)
          else 0)
      · refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 (by omega : T₂ + m ≤ T₁ + m + T₂ + m))]
        · have hp : vecPrefix (vecPrefix bx.2 (by omega : T₂ + m ≤ T₁ + m + T₂ + m)) (by omega : T₁ + m ≤ T₂ + m) =
              vecPrefix bx.2 (by omega : T₁ + m ≤ T₁ + m + T₂ + m) := by funext i; rfl
          simp [hp]
        · intro bx2 _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bx2 _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
    have hmean1 : (∑ bx : Bool × (Fin (T₂ + m) → Bool), (P.nu (T₂ + m)).pmf bx *
        phiFreq m w T₁ (vecPrefix bx.2 (by omega : T₁ + m ≤ T₂ + m))) = μPhi T₁ := by
      have hcons := P.consistent_le (show T₁ + m ≤ T₂ + m by omega)
      unfold μPhi; rw [← hcons]; unfold ProbDist.map; dsimp only
      trans (∑ bx : Bool × (Fin (T₂ + m) → Bool), ∑ bx1 : Bool × (Fin (T₁ + m) → Bool),
          if (bx.1, vecPrefix bx.2 (by omega)) = bx1 then (P.nu (T₂ + m)).pmf bx * phiFreq m w T₁ bx1.2 else 0)
      · refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 (by omega))]
        · simp
        · intro bx1 _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bx1 _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
    have hexp : ∀ bx : Bool × (Fin (T₂ + m) → Bool),
        (P.nu (T₂ + m)).pmf bx * ((phiFreq m w T₁ (vecPrefix bx.2 (by omega)) - μPhi T₁) * (phiFreq m w T₂ bx.2 - μPhi T₂)) =
        (P.nu (T₂ + m)).pmf bx * (phiFreq m w T₁ (vecPrefix bx.2 (by omega)) * phiFreq m w T₂ bx.2) -
        μPhi T₂ * ((P.nu (T₂ + m)).pmf bx * phiFreq m w T₁ (vecPrefix bx.2 (by omega))) -
        μPhi T₁ * ((P.nu (T₂ + m)).pmf bx * phiFreq m w T₂ bx.2) +
        (μPhi T₁ * μPhi T₂) * (P.nu (T₂ + m)).pmf bx := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmean2 : (∑ bx : Bool × (Fin (T₂ + m) → Bool), (P.nu (T₂ + m)).pmf bx * phiFreq m w T₂ bx.2) = μPhi T₂ := rfl
    rw [← hGq2, hmean1, hmean2, (P.nu (T₂ + m)).sum_one]; ring
  -- Bound `|E[(phiFreq_{T₁} - μPhi T₁)(phiFreq_{T₂} - μPhi T₂)]| < L / 10`!
  have hcov_small : |∑ bx : Bool × (Fin (T₂ + m) → Bool), (P.nu (T₂ + m)).pmf bx *
        ((phiFreq m w T₁ (vecPrefix bx.2 (by omega : T₁ + m ≤ T₂ + m)) - μPhi T₁) *
          (phiFreq m w T₂ bx.2 - μPhi T₂))| < L / 10 := by
    rw [hcov_phi, abs_mul]
    have ⟨hμlo, hμhi⟩ := hμPhi_in T₂ hT₂_st
    have hμ_le1 : μPhi T₂ ≤ 1 := by linarith
    have hμ_nn : 0 ≤ μPhi T₂ := by linarith
    rw [abs_of_nonneg hμ_nn]
    calc μPhi T₂ * |G (qSeq T₂, rSeq T₂) - μPhi T₁|
        ≤ 1 * |G (qSeq T₂, rSeq T₂) - μPhi T₁| := mul_le_mul_of_nonneg_right hμ_le1 (abs_nonneg _)
      _ < L / 10 := by linarith
  -- Now compare `E[(empFreq_{T₁} - μ)(empFreq_{T₂} - μ)]` with `E[(phiFreq_{T₁} - μPhi T₁)(phiFreq_{T₂} - μPhi T₂)]`
  -- on the joint `(bx, c) ~ P.nu (T₂ + m) × coinDist (T₂ + m)`!
  -- First, `E[(empFreq_{T₁} - μ)(empFreq_{T₂} - μ)] ≥ L - L / 25` by `hcauchy`!
  have hinner_emp : L - L / 25 ≤
      ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y *
        ((empFreq m w T₁ (vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) - μ) * (empFreq m w T₂ y - μ)) := by
    have hca := hcauchy hT₁1 hT₁_le_T₂
    have hEf1 : ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y *
        (empFreq m w T₁ (vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) - μ) ^ 2 = empFreqVar P m w T₁ := by
      have hpref : (P.outDist (T₂ + m)).map (fun y => vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) = P.outDist (T₁ + m) := by
        have := P.outDist_slice_general (L := T₂ + m) (k := 0) (m := T₁ + m) (by omega)
        convert this using 1; congr 1; funext y i; simp [vecPrefix, vecSlice]
      unfold empFreqVar; rw [← hpref]; unfold ProbDist.map; dsimp only
      trans (∑ y : Fin (T₂ + m) → Bool, ∑ y' : Fin (T₁ + m) → Bool,
          if vecPrefix y (by omega) = y' then (P.outDist (T₂ + m)).pmf y * (empFreq m w T₁ y' - μ) ^ 2 else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (vecPrefix y (by omega))]
        · simp
        · intro y' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have hid : 2 * (∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y *
          ((empFreq m w T₁ (vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) - μ) * (empFreq m w T₂ y - μ))) =
        empFreqVar P m w T₁ + empFreqVar P m w T₂ -
          ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y *
            (empFreq m w T₁ (vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) - empFreq m w T₂ y) ^ 2 := by
      rw [← hEf1]; unfold empFreqVar
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hL1 : L ≤ empFreqVar P m w T₁ := by
      obtain ⟨k, hk⟩ : ∃ k, T₁ = k + 1 := ⟨T₁ - 1, by omega⟩
      rw [hk]; exact ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact empFreqVar_nonneg P m w (n + 1)⟩ k
    have hL2 : L ≤ empFreqVar P m w T₂ := by
      obtain ⟨k, hk⟩ : ∃ k, T₂ = k + 1 := ⟨T₂ - 1, by omega⟩
      rw [hk]; exact ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact empFreqVar_nonneg P m w (n + 1)⟩ k
    linarith
  -- Second, for any `T ≥ T₁`, `E_{(bx, c)}[(empFreq_T(trapdoorOut) - μ - (phiFreq_T - μPhi T))^2] ≤ L / 50`!
  have hL2_approx : ∀ {T : ℕ}, T₁ ≤ T →
      ∑ bx : Bool × (Fin (T + m) → Bool), (P.nu (T + m)).pmf bx *
        ∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c *
          ((empFreq m w T (trapdoorOut bx.1 bx.2 c) - μ) - (phiFreq m w T bx.2 - μPhi T)) ^ 2 ≤ L / 50 := by
    intro T hT
    have hT1 : 1 ≤ T := le_trans hT₁1 hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    -- Bound `(a + b)^2 ≤ 2 a^2 + 2 b^2` with `a = empFreq - condEmpFreq` and `b = (condEmpFreq - phiFreq) + (μPhi T - μ)`!
    have hcond_err : (2 * ((m + b0 : ℕ) : ℝ) + 1) / (T : ℝ) + (1 / 2 : ℝ) ^ b0 ≤ L / 200 := by
      have hTc_lt : (2 * ((m + b0 : ℕ) : ℝ) + 1) / (L / 400) < (T : ℝ) :=
        lt_of_lt_of_le hT_c (by exact_mod_cast le_trans (le_trans (le_max_right T_v T_c) (le_max_left _ _)) hT)
      have h1 : (2 * ((m + b0 : ℕ) : ℝ) + 1) / (T : ℝ) < L / 400 := by
        rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ (show (0 : ℝ) < L / 400 by positivity)).mp hTc_lt]
      linarith
    have h4T_sq : (4 / (T : ℝ)) ^ 2 ≤ L / 400 := by
      have hTp_lt : 4 / Real.sqrt (L / 400) < (T : ℝ) :=
        lt_of_lt_of_le hT_p (by exact_mod_cast le_trans (le_trans (le_max_left T_p 1) (le_max_right _ _)) hT)
      have hsq_pos : 0 < Real.sqrt (L / 400) := Real.sqrt_pos.mpr (by positivity)
      have h4le : 4 / (T : ℝ) ≤ Real.sqrt (L / 400) := by
        rw [div_le_iff₀ hT_pos]; linarith [(div_lt_iff₀ hsq_pos).mp hTp_lt]
      calc (4 / (T : ℝ)) ^ 2 ≤ (Real.sqrt (L / 400)) ^ 2 := by nlinarith [show (0 : ℝ) ≤ 4 / (T : ℝ) by positivity]
        _ = L / 400 := Real.sq_sqrt (by positivity)
    have hpt : ∀ bx : Bool × (Fin (T + m) → Bool),
        (∑ c : Fin (T + m) → Bool, (coinDist (T + m)).pmf c *
          ((empFreq m w T (trapdoorOut bx.1 bx.2 c) - μ) - (phiFreq m w T bx.2 - μPhi T)) ^ 2) ≤
        2 * ((2 * ((m + b0 : ℕ) : ℝ) + 1) / (T : ℝ) + (1 / 2 : ℝ) ^ b0) + 2 * (4 / (T : ℝ)) ^ 2 := by
      intro bx
      have hsub : |(condEmpFreq bx.1 m w T bx.2 - phiFreq m w T bx.2) + (μPhi T - μ)| ≤ 4 / (T : ℝ) := by
        calc |_| ≤ |condEmpFreq bx.1 m w T bx.2 - phiFreq m w T bx.2| + |μPhi T - μ| := abs_add_le _ _
          _ ≤ 2 / (T : ℝ) + 2 / (T : ℝ) := add_le_add (condEmpFreq_sub_phiFreq_le bx.1 m w hT1 bx.2) (hμPhi_diff hT1)
          _ = 4 / (T : ℝ) := by ring
      have hsub_sq : ((condEmpFreq bx.1 m w T bx.2 - phiFreq m w T bx.2) + (μPhi T - μ)) ^ 2 ≤ (4 / (T : ℝ)) ^ 2 := by
        rw [← sq_abs ((condEmpFreq bx.1 m w T bx.2 - phiFreq m w T bx.2) + (μPhi T - μ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
      have h2sq : ∀ c : Fin (T + m) → Bool,
          ((empFreq m w T (trapdoorOut bx.1 bx.2 c) - μ) - (phiFreq m w T bx.2 - μPhi T)) ^ 2 ≤
          2 * (empFreq m w T (trapdoorOut bx.1 bx.2 c) - condEmpFreq bx.1 m w T bx.2) ^ 2 +
            2 * ((condEmpFreq bx.1 m w T bx.2 - phiFreq m w T bx.2) + (μPhi T - μ)) ^ 2 := fun c => by
        have hnn : 0 ≤ ((empFreq m w T (trapdoorOut bx.1 bx.2 c) - condEmpFreq bx.1 m w T bx.2) -
            ((condEmpFreq bx.1 m w T bx.2 - phiFreq m w T bx.2) + (μPhi T - μ))) ^ 2 := sq_nonneg _
        linarith
      calc ∑ c, (coinDist (T + m)).pmf c * ((empFreq m w T (trapdoorOut bx.1 bx.2 c) - μ) - (phiFreq m w T bx.2 - μPhi T)) ^ 2
          ≤ ∑ c, (coinDist (T + m)).pmf c *
              (2 * (empFreq m w T (trapdoorOut bx.1 bx.2 c) - condEmpFreq bx.1 m w T bx.2) ^ 2 +
               2 * ((condEmpFreq bx.1 m w T bx.2 - phiFreq m w T bx.2) + (μPhi T - μ)) ^ 2) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h2sq c) ((coinDist _).nonneg c)
        _ = 2 * (∑ c, (coinDist (T + m)).pmf c * (empFreq m w T (trapdoorOut bx.1 bx.2 c) - condEmpFreq bx.1 m w T bx.2) ^ 2) +
            2 * ((condEmpFreq bx.1 m w T bx.2 - phiFreq m w T bx.2) + (μPhi T - μ)) ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (coinDist _).sum_one, one_mul]
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        _ ≤ _ := by linarith [empFreq_cond_var_le bx.1 m w (b := b0) hT1 bx.2]
    calc _ ≤ ∑ bx : Bool × (Fin (T + m) → Bool), (P.nu (T + m)).pmf bx *
            (2 * ((2 * ((m + b0 : ℕ) : ℝ) + 1) / (T : ℝ) + (1 / 2 : ℝ) ^ b0) + 2 * (4 / (T : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun bx _ => mul_le_mul_of_nonneg_left (hpt bx) ((P.nu _).nonneg bx)
      _ = 2 * ((2 * ((m + b0 : ℕ) : ℝ) + 1) / (T : ℝ) + (1 / 2 : ℝ) ^ b0) + 2 * (4 / (T : ℝ)) ^ 2 := by
          rw [← Finset.sum_mul, (P.nu _).sum_one, one_mul]
      _ ≤ L / 50 := by linarith
  -- Combine `hinner_emp`, `hcov_small`, and `hL2_approx` via AM-GM (`|u * v| ≤ (u^2 / (2*α) + α * v^2 / 2)`)!
  -- Actually even simpler: for any reals `a1, b1, a2, b2` with `|a2| ≤ 1, |b1| ≤ 1`:
  -- `a1 * a2 - b1 * b2 = (a1 - b1) * a2 + b1 * (a2 - b2) ≤ (2 / 1) * (a1 - b1)^2 + (1/8) * a2^2 + ...`
  -- Better: `|a1 * a2 - b1 * b2| ≤ 2 * (a1 - b1)^2 + (1/8) * a2^2 + 2 * (a2 - b2)^2 + (1/8) * b1^2`!
  -- Since `|a2| ≤ 1` and `|b1| ≤ 1`, `E[a2^2] ≤ L + L/100` and `E[b1^2] ≤ 2 * E[a1^2] + 2 * E[(a1-b1)^2] ≤ 3 * L`!
  -- So `|E[a1 * a2] - E[b1 * b2]| ≤ 2*(L/50) + (1/8)*(2*L) + 2*(L/50) + (1/8)*(3*L) = (4/50 + 5/8) * L = 0.705 * L`!
  -- Since `E[a1 * a2] ≥ 0.96 * L` and `|E[b1 * b2]| < 0.1 * L`, we get `0.96 * L < 0.1 * L + 0.705 * L = 0.805 * L`, CONTRADICTION!!
  let A1 : (Bool × (Fin (T₂ + m) → Bool)) × (Fin (T₂ + m) → Bool) → ℝ := fun z =>
    empFreq m w T₁ (vecPrefix (trapdoorOut z.1.1 z.1.2 z.2) (by omega : T₁ + m ≤ T₂ + m)) - μ
  let A2 : (Bool × (Fin (T₂ + m) → Bool)) × (Fin (T₂ + m) → Bool) → ℝ := fun z =>
    empFreq m w T₂ (trapdoorOut z.1.1 z.1.2 z.2) - μ
  let B1 : (Bool × (Fin (T₂ + m) → Bool)) × (Fin (T₂ + m) → Bool) → ℝ := fun z =>
    phiFreq m w T₁ (vecPrefix z.1.2 (by omega : T₁ + m ≤ T₂ + m)) - μPhi T₁
  let B2 : (Bool × (Fin (T₂ + m) → Bool)) × (Fin (T₂ + m) → Bool) → ℝ := fun z =>
    phiFreq m w T₂ z.1.2 - μPhi T₂
  let Wz : (Bool × (Fin (T₂ + m) → Bool)) × (Fin (T₂ + m) → Bool) → ℝ := fun z =>
    (P.nu (T₂ + m)).pmf z.1 * (coinDist (T₂ + m)).pmf z.2
  have hWz_nn : ∀ z, 0 ≤ Wz z := fun z => mul_nonneg ((P.nu _).nonneg z.1) ((coinDist _).nonneg z.2)
  have hEA1A2 : L - L / 25 ≤ ∑ z, Wz z * (A1 z * A2 z) := by
    refine le_trans hinner_emp (le_of_eq ?_)
    unfold StationaryJointProcess.outDist Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod
    dsimp only
    trans (∑ y : Fin (T₂ + m) → Bool, ∑ bx : Bool × (Fin (T₂ + m) → Bool),
        ∑ z : (Bool × (Fin (T₂ + m) → Bool)) × (Fin (T₂ + m) → Bool),
          if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) then
            Wz z * ((empFreq m w T₁ (vecPrefix y (by omega)) - μ) * (empFreq m w T₂ y - μ))
          else 0)
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun bx _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    · rw [Finset.sum_comm]; conv_lhs => arg 2; ext bx; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.1]
      · rw [Finset.sum_eq_single (trapdoorOut z.1.1 z.1.2 z.2)]
        · simp [A1, A2]
        · intro y _ hne; simp [Prod.mk.injEq, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro bx _ hne; apply Finset.sum_eq_zero; intro y _; simp [Prod.mk.injEq, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hEB1B2 : |∑ z, Wz z * (B1 z * B2 z)| < L / 10 := by
    have heq : (∑ z, Wz z * (B1 z * B2 z)) =
        ∑ bx : Bool × (Fin (T₂ + m) → Bool), (P.nu (T₂ + m)).pmf bx *
          ((phiFreq m w T₁ (vecPrefix bx.2 (by omega : T₁ + m ≤ T₂ + m)) - μPhi T₁) *
            (phiFreq m w T₂ bx.2 - μPhi T₂)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bx _ => ?_
      trans ((∑ c : Fin (T₂ + m) → Bool, (coinDist (T₂ + m)).pmf c) *
          ((P.nu (T₂ + m)).pmf bx * ((phiFreq m w T₁ (vecPrefix bx.2 (by omega)) - μPhi T₁) * (phiFreq m w T₂ bx.2 - μPhi T₂))))
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by unfold Wz B1 B2; ring
      · rw [(coinDist _).sum_one, one_mul]
    rw [heq]; exact hcov_small
  have hEA2sq : ∑ z, Wz z * (A2 z) ^ 2 ≤ L + L / 100 := by
    have heq : (∑ z, Wz z * (A2 z) ^ 2) = empFreqVar P m w T₂ := by
      have hQ : P.outDist (T₂ + m) = Q_nu (P.nu (T₂ + m)) := rfl
      unfold empFreqVar; rw [hQ]
      unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod
      dsimp only; symm
      trans (∑ y : Fin (T₂ + m) → Bool, ∑ bx : Bool × (Fin (T₂ + m) → Bool),
          ∑ z : (Bool × (Fin (T₂ + m) → Bool)) × (Fin (T₂ + m) → Bool),
            if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) then Wz z * (empFreq m w T₂ y - μ) ^ 2 else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · rw [Finset.sum_comm]; conv_lhs => arg 2; ext bx; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single z.1]
        · rw [Finset.sum_eq_single (trapdoorOut z.1.1 z.1.2 z.2)]
          · simp [A2]
          · intro y _ hne; simp [Prod.mk.injEq, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro bx _ hne; apply Finset.sum_eq_zero; intro y _; simp [Prod.mk.injEq, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact le_of_lt hvT₂
  have hEA1sq : ∑ z, Wz z * (A1 z) ^ 2 ≤ L + L / 100 := by
    have hEf1 : ∑ y : Fin (T₂ + m) → Bool, (P.outDist (T₂ + m)).pmf y *
        (empFreq m w T₁ (vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) - μ) ^ 2 = empFreqVar P m w T₁ := by
      have hpref : (P.outDist (T₂ + m)).map (fun y => vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) = P.outDist (T₁ + m) := by
        have := P.outDist_slice_general (L := T₂ + m) (k := 0) (m := T₁ + m) (by omega)
        convert this using 1; congr 1; funext y i; simp [vecPrefix, vecSlice]
      unfold empFreqVar; rw [← hpref]; unfold ProbDist.map; dsimp only
      trans (∑ y : Fin (T₂ + m) → Bool, ∑ y' : Fin (T₁ + m) → Bool,
          if vecPrefix y (by omega) = y' then (P.outDist (T₂ + m)).pmf y * (empFreq m w T₁ y' - μ) ^ 2 else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (vecPrefix y (by omega))]
        · simp
        · intro y' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have heq : (∑ z, Wz z * (A1 z) ^ 2) = empFreqVar P m w T₁ := by
      rw [← hEf1]
      unfold StationaryJointProcess.outDist Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod
      dsimp only; symm
      trans (∑ y : Fin (T₂ + m) → Bool, ∑ bx : Bool × (Fin (T₂ + m) → Bool),
          ∑ z : (Bool × (Fin (T₂ + m) → Bool)) × (Fin (T₂ + m) → Bool),
            if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) then
              Wz z * (empFreq m w T₁ (vecPrefix y (by omega : T₁ + m ≤ T₂ + m)) - μ) ^ 2
            else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by by_cases h : (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) <;> simp [h, Wz]
      · rw [Finset.sum_comm]; conv_lhs => arg 2; ext bx; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single z.1]
        · rw [Finset.sum_eq_single (trapdoorOut z.1.1 z.1.2 z.2)]
          · simp [A1]
          · intro y _ hne; simp [Prod.mk.injEq, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro bx _ hne; apply Finset.sum_eq_zero; intro y _; simp [Prod.mk.injEq, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact le_of_lt hvT₁
  have hE_diff2 : ∑ z, Wz z * (A2 z - B2 z) ^ 2 ≤ L / 50 := by
    have heq : (∑ z, Wz z * (A2 z - B2 z) ^ 2) =
        ∑ bx : Bool × (Fin (T₂ + m) → Bool), (P.nu (T₂ + m)).pmf bx *
          ∑ c : Fin (T₂ + m) → Bool, (coinDist (T₂ + m)).pmf c *
            ((empFreq m w T₂ (trapdoorOut bx.1 bx.2 c) - μ) - (phiFreq m w T₂ bx.2 - μPhi T₂)) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bx _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by unfold Wz A2 B2; ring
    rw [heq]; exact hL2_approx hT₁_le_T₂
  have hE_diff1 : ∑ z, Wz z * (A1 z - B1 z) ^ 2 ≤ L / 50 := by
    -- Marginalize `(bx, c)` from `T₂ + m` to `T₁ + m` using `P.consistent_le` and coin splitting!
    have heq : (∑ z, Wz z * (A1 z - B1 z) ^ 2) =
        ∑ bx : Bool × (Fin (T₁ + m) → Bool), (P.nu (T₁ + m)).pmf bx *
          ∑ c : Fin (T₁ + m) → Bool, (coinDist (T₁ + m)).pmf c *
            ((empFreq m w T₁ (trapdoorOut bx.1 bx.2 c) - μ) - (phiFreq m w T₁ bx.2 - μPhi T₁)) ^ 2 := by
      let eC : (Fin (T₂ + m) → Bool) ≃ ((Fin (T₁ + m) → Bool) × (Fin (T₂ - T₁) → Bool)) :=
        { toFun := fun c => (vecPrefix c (by omega), vecSlice c (T₁ + m) (by omega))
          invFun := fun ⟨c1, c2⟩ i => if h : i.1 < T₁ + m then c1 ⟨i.1, h⟩ else c2 ⟨i.1 - (T₁ + m), by omega⟩
          left_inv := fun c => funext fun i => by
            by_cases h : i.1 < T₁ + m
            · change (if h' : i.1 < T₁ + m then c ⟨i.1, by omega⟩ else _) = c i; rw [dif_pos h]
            · change (if h' : i.1 < T₁ + m then _ else c ⟨T₁ + m + (i.1 - (T₁ + m)), by omega⟩) = c i
              rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨c1, c2⟩ => Prod.ext
            (funext fun i => by change (if h : i.1 < T₁ + m then c1 ⟨i.1, h⟩ else _) = c1 i; rw [dif_pos i.2])
            (funext fun i => by
              have hnot : ¬ (T₁ + m + i.1 < T₁ + m) := by omega
              change (if h : T₁ + m + i.1 < T₁ + m then _ else c2 ⟨T₁ + m + i.1 - (T₁ + m), by omega⟩) = c2 i
              rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega) }
      have hout_pre : ∀ (s : Bool) (x : Fin (T₂ + m) → Bool) (c1 : Fin (T₁ + m) → Bool) (c2 : Fin (T₂ - T₁) → Bool),
          vecPrefix (trapdoorOut s x (eC.symm (c1, c2))) (by omega : T₁ + m ≤ T₂ + m) =
            trapdoorOut s (vecPrefix x (by omega : T₁ + m ≤ T₂ + m)) c1 := by
        intro s x c1 c2
        have hst : ∀ j : Fin (T₁ + m + 1),
            stateAt s x (eC.symm (c1, c2)) ⟨j.1, by omega⟩ = stateAt s (vecPrefix x (by omega)) c1 j := by
          intro j; induction j using Fin.induction with
          | zero => rfl
          | succ a iha =>
            have hidx : (⟨a.succ.1, by omega⟩ : Fin (T₂ + m + 1)) = (⟨a.1, by omega⟩ : Fin (T₂ + m)).succ :=
              Fin.ext (by simp [Fin.val_succ])
            rw [hidx, stateAt_succ, stateAt_succ]
            have hcs : (⟨a.1, by omega⟩ : Fin (T₂ + m)).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
            rw [hcs, iha]
            have hc : eC.symm (c1, c2) ⟨a.1, by omega⟩ = c1 a := by
              change (if h : a.1 < T₁ + m then c1 ⟨a.1, h⟩ else _) = c1 a; rw [dif_pos a.2]
            rw [hc]; rfl
        funext i; unfold vecPrefix trapdoorOut
        have hcs : (⟨i.1, by omega⟩ : Fin (T₂ + m)).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
        rw [hcs, hst]
        have hc : eC.symm (c1, c2) ⟨i.1, by omega⟩ = c1 i := by
          change (if h : i.1 < T₁ + m then c1 ⟨i.1, h⟩ else _) = c1 i; rw [dif_pos i.2]
        rw [hc]; rfl
      rw [Fintype.sum_prod_type]
      trans (∑ bx : Bool × (Fin (T₂ + m) → Bool), (P.nu (T₂ + m)).pmf bx *
          ∑ c1 : Fin (T₁ + m) → Bool, (coinDist (T₁ + m)).pmf c1 *
            ((empFreq m w T₁ (trapdoorOut bx.1 (vecPrefix bx.2 (by omega)) c1) - μ) -
              (phiFreq m w T₁ (vecPrefix bx.2 (by omega)) - μPhi T₁)) ^ 2)
      · refine Finset.sum_congr rfl fun bx _ => ?_
        rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        have hcoin : ∀ c2, (coinDist (T₂ + m)).pmf (eC.symm (c1, c2)) =
            (coinDist (T₁ + m)).pmf c1 * (coinDist (T₂ - T₁)).pmf c2 := fun c2 => by
          simp only [coinDist_pmf, ← pow_add]; congr 1; omega
        trans (∑ c2 : Fin (T₂ - T₁) → Bool, (coinDist (T₂ - T₁)).pmf c2 *
            ((P.nu (T₂ + m)).pmf bx * ((coinDist (T₁ + m)).pmf c1 *
              ((empFreq m w T₁ (trapdoorOut bx.1 (vecPrefix bx.2 (by omega)) c1) - μ) -
                (phiFreq m w T₁ (vecPrefix bx.2 (by omega)) - μPhi T₁)) ^ 2)))
        · refine Finset.sum_congr rfl fun c2 _ => ?_
          unfold Wz A1 B1; rw [hout_pre, hcoin c2]; ring
        · rw [← Finset.sum_mul, (coinDist (T₂ - T₁)).sum_one, one_mul]
      · have hcons := P.consistent_le (show T₁ + m ≤ T₂ + m by omega)
        rw [← hcons]; unfold ProbDist.map; dsimp only
        trans (∑ bx : Bool × (Fin (T₂ + m) → Bool), ∑ bx1 : Bool × (Fin (T₁ + m) → Bool),
            if (bx.1, vecPrefix bx.2 (by omega)) = bx1 then
              (P.nu (T₂ + m)).pmf bx * ∑ c1 : Fin (T₁ + m) → Bool, (coinDist (T₁ + m)).pmf c1 *
                ((empFreq m w T₁ (trapdoorOut bx1.1 bx1.2 c1) - μ) - (phiFreq m w T₁ bx1.2 - μPhi T₁)) ^ 2
            else 0)
        · refine Finset.sum_congr rfl fun bx _ => ?_
          rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 (by omega))]
          · simp
          · intro bx1 _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bx1 _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
    rw [heq]; exact hL2_approx le_rfl
  have hEB1sq : ∑ z, Wz z * (B1 z) ^ 2 ≤ 3 * L := by
    have hpt : ∀ z, (B1 z) ^ 2 ≤ 2 * (A1 z) ^ 2 + 2 * (A1 z - B1 z) ^ 2 := fun z => by
      have : 0 ≤ (A1 z + (A1 z - B1 z)) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (A1 z - 2 * (A1 z - B1 z)), sq_nonneg (A1 z + (B1 z - A1 z))]
    calc ∑ z, Wz z * (B1 z) ^ 2
        ≤ ∑ z, Wz z * (2 * (A1 z) ^ 2 + 2 * (A1 z - B1 z) ^ 2) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hWz_nn z)
      _ = 2 * (∑ z, Wz z * (A1 z) ^ 2) + 2 * (∑ z, Wz z * (A1 z - B1 z) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun z _ => by ring
      _ ≤ 2 * (L + L / 100) + 2 * (L / 50) := by linarith
      _ ≤ 3 * L := by linarith
  -- Pointwise AM-GM: `A1*A2 - B1*B2 ≤ 2*(A1-B1)^2 + (1/8)*A2^2 + 2*(A2-B2)^2 + (1/8)*B1^2`!
  have hAMGM : ∀ z, A1 z * A2 z - B1 z * B2 z ≤
      2 * (A1 z - B1 z) ^ 2 + (1 / 8 : ℝ) * (A2 z) ^ 2 + 2 * (A2 z - B2 z) ^ 2 + (1 / 8 : ℝ) * (B1 z) ^ 2 := fun z => by
    have h1 : 0 ≤ (2 * (A1 z - B1 z) - (1 / 2 : ℝ) * A2 z) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (2 * (A2 z - B2 z) - (1 / 2 : ℝ) * B1 z) ^ 2 := sq_nonneg _
    linarith
  have hcontra : (∑ z, Wz z * (A1 z * A2 z)) - (∑ z, Wz z * (B1 z * B2 z)) ≤
      2 * (L / 50) + (1 / 8 : ℝ) * (L + L / 100) + 2 * (L / 50) + (1 / 8 : ℝ) * (3 * L) := by
    have hsub : (∑ z, Wz z * (A1 z * A2 z)) - (∑ z, Wz z * (B1 z * B2 z)) =
        ∑ z, Wz z * (A1 z * A2 z - B1 z * B2 z) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [hsub]
    have h4sum : (∑ z, Wz z * (2 * (A1 z - B1 z) ^ 2 + (1 / 8 : ℝ) * (A2 z) ^ 2 +
            2 * (A2 z - B2 z) ^ 2 + (1 / 8 : ℝ) * (B1 z) ^ 2)) =
        2 * (∑ z, Wz z * (A1 z - B1 z) ^ 2) + (1 / 8 : ℝ) * (∑ z, Wz z * (A2 z) ^ 2) +
          2 * (∑ z, Wz z * (A2 z - B2 z) ^ 2) + (1 / 8 : ℝ) * (∑ z, Wz z * (B1 z) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have s1 : (∑ z, Wz z * (2 * (A1 z - B1 z) ^ 2)) = ∑ z, 2 * (Wz z * (A1 z - B1 z) ^ 2) :=
        Finset.sum_congr rfl fun z _ => by ring
      have s2 : (∑ z, Wz z * ((1 / 8 : ℝ) * (A2 z) ^ 2)) = ∑ z, (1 / 8 : ℝ) * (Wz z * (A2 z) ^ 2) :=
        Finset.sum_congr rfl fun z _ => by ring
      have s3 : (∑ z, Wz z * (2 * (A2 z - B2 z) ^ 2)) = ∑ z, 2 * (Wz z * (A2 z - B2 z) ^ 2) :=
        Finset.sum_congr rfl fun z _ => by ring
      have s4 : (∑ z, Wz z * ((1 / 8 : ℝ) * (B1 z) ^ 2)) = ∑ z, (1 / 8 : ℝ) * (Wz z * (B1 z) ^ 2) :=
        Finset.sum_congr rfl fun z _ => by ring
      rw [s1, s2, s3, s4]
    calc ∑ z, Wz z * (A1 z * A2 z - B1 z * B2 z)
        ≤ ∑ z, Wz z * (2 * (A1 z - B1 z) ^ 2 + (1 / 8 : ℝ) * (A2 z) ^ 2 +
            2 * (A2 z - B2 z) ^ 2 + (1 / 8 : ℝ) * (B1 z) ^ 2) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hAMGM z) (hWz_nn z)
      _ = 2 * (∑ z, Wz z * (A1 z - B1 z) ^ 2) + (1 / 8 : ℝ) * (∑ z, Wz z * (A2 z) ^ 2) +
          2 * (∑ z, Wz z * (A2 z - B2 z) ^ 2) + (1 / 8 : ℝ) * (∑ z, Wz z * (B1 z) ^ 2) := h4sum
      _ ≤ _ := by linarith
  have hEB_le : ∑ z, Wz z * (B1 z * B2 z) < L / 10 := lt_of_le_of_lt (le_abs_self _) hEB1B2
  linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
