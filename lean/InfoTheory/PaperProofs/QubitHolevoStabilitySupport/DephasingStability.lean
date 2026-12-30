import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.ResolventPauli

/-!
# Theorem 2: Unconditional Quantitative Stability for Singular-Choi Dephasing Channels

Proves Theorem 2 (`thm:dephasing`) of the manuscript unconditionally (without Assumption 1):
for any unitarily equivalent non-unitary qubit dephasing channel `N = U ∘ D_p ∘ V` with
`p ∈ (0, 1/2]` and unitaries `U, V ∈ U(2)`, every `n ≥ 1`, and every finite `n`-qubit ensemble
`E = {P(x), ρ(x)}` with single-site marginals `ρ_{x,j}`:
  `n * χ(N) - χ(N^{⊗ n}; E) ≥ (8 * p * (1 - p) / Real.log 2) * ∑ x, P(x) * max_j det(ρ_{x,j})`.
Moreover, `χ(N^{⊗ n}; E) = n * χ(N)` holds if and only if
`N^{⊗ n}(ρ̄) = (2^n)⁻¹ • I_{2^n}` and every signal `ρ(x)` with `P(x) > 0` is a rotated
computational-basis product state `(V^*)^{\otimes n} |a⟩⟨a| V^{\otimes n}` for some `a : Fin (2 ^ n)`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-! ### `kronPowerMat` Entrywise Formula and Basic Algebra -/

lemma kronPowerMat_apply {n : ℕ} (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (i k : Fin (2 ^ n)) :
    kronPowerMat n f i k = ∏ j : Fin n, f j (bitOfIdx n i j) (bitOfIdx n k j) := by
  induction n with
  | zero => simp [kronPowerMat]
  | succ m ih =>
    have hi_div : i.1 / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using i.2)
    have hk_div : k.1 / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using k.2)
    have hbit_cast : ∀ (idx : Fin (2 ^ (m + 1))) (hdiv : idx.1 / 2 < 2 ^ m) (j : Fin m),
        bitOfIdx (m + 1) idx j.castSucc = bitOfIdx m ⟨idx.1 / 2, hdiv⟩ j := by
      intro idx hdiv j
      ext
      have hj : m - j.1 = (m - 1 - j.1) + 1 := by omega
      simp only [bitOfIdx, Fin.val_castSucc, Nat.add_sub_cancel, hj, pow_succ,
        mul_comm (2 ^ (m - 1 - j.1)) 2, ← Nat.div_div_eq_div_mul]
    have hbit_last : ∀ (idx : Fin (2 ^ (m + 1))),
        bitOfIdx (m + 1) idx (Fin.last m) = ⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩ := by
      intro idx; ext; simp [bitOfIdx]
    rw [Fin.prod_univ_castSucc]
    change kronPowerMat m (fun i => f i.castSucc) ⟨i.1 / 2, hi_div⟩ ⟨k.1 / 2, hk_div⟩ *
      f (Fin.last m) ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩ = _
    rw [ih (fun j => f j.castSucc) ⟨i.1 / 2, hi_div⟩ ⟨k.1 / 2, hk_div⟩]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [hbit_cast i hi_div j, hbit_cast k hk_div j]
    · rw [hbit_last i, hbit_last k]

lemma kronPowerMat_conjTranspose {n : ℕ} (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (kronPowerMat n f)ᴴ = kronPowerMat n (fun j => (f j)ᴴ) := by
  ext i k
  simp only [Matrix.conjTranspose_apply, kronPowerMat_apply, star_prod]

lemma kronPowerMat_mul {n : ℕ} (f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    kronPowerMat n f * kronPowerMat n g = kronPowerMat n (fun j => f j * g j) := by
  ext i k
  simp only [Matrix.mul_apply, kronPowerMat_apply]
  rw [← Equiv.sum_comp (bitEquiv n).symm]
  simp only [bitEquiv, Equiv.coe_fn_symm_mk, bitOfIdx_idxOfBits]
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin n) (c : Fin 2) => f j (bitOfIdx n i j) c * g j c (bitOfIdx n k j))]

lemma kronPowerMat_one (n : ℕ) :
    kronPowerMat n (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext i k
  rw [kronPowerMat_apply]
  by_cases hik : i = k
  · subst hik
    simp [Matrix.one_apply]
  · rw [Matrix.one_apply_ne hik]
    have hne : ∃ j : Fin n, bitOfIdx n i j ≠ bitOfIdx n k j := by
      by_contra h
      push Not at h
      apply hik
      have hfun : bitOfIdx n i = bitOfIdx n k := funext h
      exact (bitEquiv n).injective hfun
    rcases hne with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

lemma kronPowerMat_unitary {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    (kronPowerMat n (fun _ => U))ᴴ * kronPowerMat n (fun _ => U) = 1 := by
  rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
  simp only [hU, kronPowerMat_one]

lemma kronPowerMat_unitary_right {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * Uᴴ = 1) :
    kronPowerMat n (fun _ => U) * (kronPowerMat n (fun _ => U))ᴴ = 1 := by
  rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
  simp only [hU, kronPowerMat_one]

lemma channelPowerApply_posSemidef {n : ℕ} (N : QuantumChannel 2 2)
    {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hρ : ρ.PosSemidef) :
    (channelPowerApply N n ρ).PosSemidef := by
  unfold channelPowerApply
  exact posSemidef_finset_sum _ fun s _ => hρ.mul_mul_conjTranspose_same _

lemma channelPowerApply_trace {n : ℕ} (N : QuantumChannel 2 2)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (channelPowerApply N n ρ).trace = ρ.trace := by
  unfold channelPowerApply
  rw [Matrix.trace_sum]
  have h1 : ∀ s : Fin n → Fin N.numKraus,
      (kronPowerMat n (fun i => N.kraus (s i)) * ρ * (kronPowerMat n (fun i => N.kraus (s i)))ᴴ).trace =
      (kronPowerMat n (fun i => (N.kraus (s i))ᴴ * N.kraus (s i)) * ρ).trace := by
    intro s
    rw [Matrix.trace_mul_cycle, kronPowerMat_conjTranspose, kronPowerMat_mul]
  simp_rw [h1, ← Matrix.trace_sum, ← Matrix.sum_mul]
  have hsum : ∑ s : Fin n → Fin N.numKraus, kronPowerMat n (fun i => (N.kraus (s i))ᴴ * N.kraus (s i)) = 1 := by
    ext i k
    simp only [Matrix.sum_apply, kronPowerMat_apply]
    rw [← Fintype.prod_sum (fun (j : Fin n) (a : Fin N.numKraus) =>
      ((N.kraus a)ᴴ * N.kraus a) (bitOfIdx n i j) (bitOfIdx n k j))]
    have htp : ∀ j : Fin n,
        ∑ a : Fin N.numKraus, ((N.kraus a)ᴴ * N.kraus a) (bitOfIdx n i j) (bitOfIdx n k j) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (bitOfIdx n i j) (bitOfIdx n k j) := by
      intro j
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M (bitOfIdx n i j) (bitOfIdx n k j))
        N.tracePreserving
      simpa [Matrix.sum_apply] using this
    simp_rw [htp, ← kronPowerMat_apply, kronPowerMat_one]
  rw [hsum, Matrix.one_mul]

lemma channelPowerApply_eq_of_applyMat_eq {n : ℕ} (N₁ N₂ : QuantumChannel 2 2)
    (heq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, N₁.applyMat X = N₂.applyMat X)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    channelPowerApply N₁ n ρ = channelPowerApply N₂ n ρ := by
  ext i k
  unfold channelPowerApply
  simp only [Matrix.sum_apply, Matrix.mul_apply, kronPowerMat_conjTranspose, kronPowerMat_apply]
  have hdecomp : ∀ (N : QuantumChannel 2 2),
      ∑ s : Fin n → Fin N.numKraus,
        ∑ x : Fin (2 ^ n),
          (∑ y : Fin (2 ^ n), (∏ j : Fin n, N.kraus (s j) (bitOfIdx n i j) (bitOfIdx n y j)) * ρ y x) *
            ∏ j : Fin n, (N.kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n k j) =
      ∑ y : Fin (2 ^ n), ∑ x : Fin (2 ^ n),
        ρ y x * ∏ j : Fin n,
          (N.applyMat (Matrix.single (bitOfIdx n y j) (bitOfIdx n x j) 1))
            (bitOfIdx n i j) (bitOfIdx n k j) := by
    intro N
    have hswap : ∀ s : Fin n → Fin N.numKraus,
        ∑ x : Fin (2 ^ n),
          (∑ y : Fin (2 ^ n), (∏ j : Fin n, N.kraus (s j) (bitOfIdx n i j) (bitOfIdx n y j)) * ρ y x) *
            ∏ j : Fin n, (N.kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n k j) =
        ∑ y : Fin (2 ^ n), ∑ x : Fin (2 ^ n),
          ρ y x * ∏ j : Fin n,
            (N.kraus (s j) (bitOfIdx n i j) (bitOfIdx n y j) *
              (N.kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n k j)) := by
      intro s
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin n) (a : Fin N.numKraus) =>
      N.kraus a (bitOfIdx n i j) (bitOfIdx n y j) * (N.kraus a)ᴴ (bitOfIdx n x j) (bitOfIdx n k j))]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [QuantumChannel.applyMat, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (bitOfIdx n x j)]
    · rw [Finset.sum_eq_single (bitOfIdx n y j)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      have h0 : ∑ b : Fin 2, N.kraus a (bitOfIdx n i j) b *
          (if bitOfIdx n y j = b ∧ bitOfIdx n x j = c then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [hc.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp N₁, hdecomp N₂]
  simp_rw [heq]

/-! ### Standard Qubit Dephasing Channel `D_p` and Hamming-Distance Damping -/

/-- Standard qubit dephasing channel `D_p(X) = (1 - p) X + p Z X Z` for `p ∈ [0, 1]`. -/
def dephasingChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QuantumChannel 2 2 where
  numKraus := 2
  kraus := fun a =>
    if a = 0 then ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    else ((Real.sqrt p : ℝ) : ℂ) • pauliZ
  tracePreserving := by
    rw [Fin.sum_univ_two]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    have hZ2 : pauliZ * pauliZ = 1 := pauli_mul_self 2
    have hZH : pauliZᴴ = pauliZ := (pauli_isHermitian 2).eq
    simp only [↓reduceIte, if_neg h01, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hZH, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, hZ2]
    have h1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = 1 - (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
    have h2 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    rw [h1, h2]
    ext i k; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one]; ring

lemma dephasingChannel_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (dephasingChannel p hp0 hp1).applyMat X =
      ((1 - p : ℝ) : ℂ) • X + (p : ℂ) • (pauliZ * X * pauliZ) := by
  unfold QuantumChannel.applyMat dephasingChannel
  rw [Fin.sum_univ_two]
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hZH : pauliZᴴ = pauliZ := (pauli_isHermitian 2).eq
  simp only [↓reduceIte, if_neg h01, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hZH, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
    Matrix.mul_one]
  have h1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have h2 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  rw [h1, h2]

/-- Hamming distance between `n`-bit indices `a, b : Fin (2 ^ n)`. -/
def hammingDist (n : ℕ) (a b : Fin (2 ^ n)) : ℕ :=
  (Finset.univ.filter fun j : Fin n => bitOfIdx n a j ≠ bitOfIdx n b j).card

lemma hammingDist_self (n : ℕ) (a : Fin (2 ^ n)) : hammingDist n a a = 0 := by
  simp [hammingDist]

lemma hammingDist_pos_of_ne {n : ℕ} {a b : Fin (2 ^ n)} (hab : a ≠ b) :
    1 ≤ hammingDist n a b := by
  have hex : ∃ j : Fin n, bitOfIdx n a j ≠ bitOfIdx n b j := by
    by_contra h
    push Not at h
    exact hab ((bitEquiv n).injective (funext h))
  rcases hex with ⟨j, hj⟩
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Exact entrywise action of `D_p^{⊗ n}`: off-diagonal entry `(a, b)` is damped by `(1 - 2p)^{d_H(a,b)}`. -/
lemma dephasingChannel_power_apply {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a b : Fin (2 ^ n)) :
    channelPowerApply (dephasingChannel p hp0 hp1) n ρ a b =
      (((1 - 2 * p : ℝ) ^ hammingDist n a b : ℝ) : ℂ) * ρ a b := by
  unfold channelPowerApply
  simp only [Matrix.sum_apply, Matrix.mul_apply, kronPowerMat_conjTranspose, kronPowerMat_apply]
  have hdiag : ∀ (s : Fin n → Fin 2) (x y : Fin (2 ^ n)),
      (∏ j : Fin n, (dephasingChannel p hp0 hp1).kraus (s j) (bitOfIdx n a j) (bitOfIdx n y j)) *
        ρ y x *
        (∏ j : Fin n, ((dephasingChannel p hp0 hp1).kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n b j)) =
      if y = a ∧ x = b then
        (∏ j : Fin n, (dephasingChannel p hp0 hp1).kraus (s j) (bitOfIdx n a j) (bitOfIdx n a j) *
          ((dephasingChannel p hp0 hp1).kraus (s j))ᴴ (bitOfIdx n b j) (bitOfIdx n b j)) * ρ a b
      else 0 := by
    intro s x y
    by_cases hya : y = a
    · by_cases hxb : x = b
      · subst hya hxb
        simp only [and_self, ↓reduceIte, Finset.prod_mul_distrib]; ring
      · rw [if_neg (by tauto)]
        have hex : ∃ j : Fin n, bitOfIdx n x j ≠ bitOfIdx n b j := by
          by_contra h; push Not at h; exact hxb ((bitEquiv n).injective (funext h))
        rcases hex with ⟨j, hj⟩
        have h0 : ((dephasingChannel p hp0 hp1).kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n b j) = 0 := by
          unfold dephasingChannel
          by_cases hs : s j = 0
          · simp [hs, Matrix.conjTranspose_apply, Matrix.one_apply_ne hj.symm]
          · have hZ : pauliZ (bitOfIdx n b j) (bitOfIdx n x j) = 0 := by
              generalize bitOfIdx n b j = u at hj ⊢; generalize bitOfIdx n x j = v at hj ⊢
              fin_cases u <;> fin_cases v <;> simp_all [pauliZ]
            simp [hs, Matrix.conjTranspose_apply, hZ]
        have hprod0 : ∏ j : Fin n, ((dephasingChannel p hp0 hp1).kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n b j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) h0
        rw [hprod0, mul_zero]
    · rw [if_neg (by tauto)]
      have hex : ∃ j : Fin n, bitOfIdx n a j ≠ bitOfIdx n y j := by
        by_contra h; push Not at h; exact hya ((bitEquiv n).injective (funext h)).symm
      rcases hex with ⟨j, hj⟩
      have h0 : (dephasingChannel p hp0 hp1).kraus (s j) (bitOfIdx n a j) (bitOfIdx n y j) = 0 := by
        unfold dephasingChannel
        by_cases hs : s j = 0
        · simp [hs, Matrix.one_apply_ne hj]
        · have hZ : pauliZ (bitOfIdx n a j) (bitOfIdx n y j) = 0 := by
            generalize bitOfIdx n a j = u at hj ⊢; generalize bitOfIdx n y j = v at hj ⊢
            fin_cases u <;> fin_cases v <;> simp_all [pauliZ]
          simp [hs, hZ]
      have hprod0 : ∏ j : Fin n, (dephasingChannel p hp0 hp1).kraus (s j) (bitOfIdx n a j) (bitOfIdx n y j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) h0
      rw [hprod0, zero_mul, zero_mul]
  have hterm : ∀ s : Fin n → Fin 2,
      (∑ x : Fin (2 ^ n),
        (∑ y : Fin (2 ^ n), (∏ j : Fin n, (dephasingChannel p hp0 hp1).kraus (s j) (bitOfIdx n a j) (bitOfIdx n y j)) * ρ y x) *
          ∏ j : Fin n, ((dephasingChannel p hp0 hp1).kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n b j)) =
      (∏ j : Fin n, (dephasingChannel p hp0 hp1).kraus (s j) (bitOfIdx n a j) (bitOfIdx n a j) *
        ((dephasingChannel p hp0 hp1).kraus (s j))ᴴ (bitOfIdx n b j) (bitOfIdx n b j)) * ρ a b := by
    intro s
    simp_rw [Finset.sum_mul, hdiag]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro y _ hya; simp [hya]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hxb
      exact Finset.sum_eq_zero fun y _ => by simp [hxb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_eq : ∑ s : Fin n → Fin (dephasingChannel p hp0 hp1).numKraus,
      ∑ x : Fin (2 ^ n),
        (∑ y : Fin (2 ^ n), (∏ j : Fin n, (dephasingChannel p hp0 hp1).kraus (s j) (bitOfIdx n a j) (bitOfIdx n y j)) * ρ y x) *
          ∏ j : Fin n, ((dephasingChannel p hp0 hp1).kraus (s j))ᴴ (bitOfIdx n x j) (bitOfIdx n b j) =
      (∑ s : Fin n → Fin 2,
        ∏ j : Fin n, (dephasingChannel p hp0 hp1).kraus (s j) (bitOfIdx n a j) (bitOfIdx n a j) *
          ((dephasingChannel p hp0 hp1).kraus (s j))ᴴ (bitOfIdx n b j) (bitOfIdx n b j)) * ρ a b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => hterm s
  rw [hsum_eq]
  congr 1
  rw [← Fintype.prod_sum (fun (j : Fin n) (c : Fin 2) =>
    (dephasingChannel p hp0 hp1).kraus c (bitOfIdx n a j) (bitOfIdx n a j) *
      ((dephasingChannel p hp0 hp1).kraus c)ᴴ (bitOfIdx n b j) (bitOfIdx n b j))]
  have hsite : ∀ j : Fin n,
      (∑ c : Fin 2, (dephasingChannel p hp0 hp1).kraus c (bitOfIdx n a j) (bitOfIdx n a j) *
        ((dephasingChannel p hp0 hp1).kraus c)ᴴ (bitOfIdx n b j) (bitOfIdx n b j)) =
      if bitOfIdx n a j ≠ bitOfIdx n b j then ((1 - 2 * p : ℝ) : ℂ) else 1 := by
    intro j
    rw [Fin.sum_univ_two]
    have h1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = 1 - (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
    have h2 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    generalize bitOfIdx n a j = u
    generalize bitOfIdx n b j = v
    fin_cases u <;> fin_cases v <;>
      simp [dephasingChannel, pauliZ, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.ofReal_sub, Complex.ofReal_mul]
    · linear_combination h1 + h2
    · linear_combination h1 - h2
    · linear_combination h1 - h2
    · linear_combination h1 + h2
  trans ∏ j : Fin n, if bitOfIdx n a j ≠ bitOfIdx n b j then ((1 - 2 * p : ℝ) : ℂ) else 1
  · exact Finset.prod_congr rfl fun j _ => hsite j
  · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Complex.ofReal_pow]
    rfl

/-! ### Linear-Entropy Lower Bound and Exact Max-Entropy Characterization -/

/-- For every density matrix `ω`, `S(ω) ≥ (1 - Re Tr(ω²)) / ln 2`. -/
lemma matEntropy_ge_linear_entropy {d : ℕ} (ω : DensityMatrix d) :
    (1 - (ω.mat * ω.mat).trace.re) / Real.log 2 ≤ matEntropy ω.mat := by
  have hH := ω.posSemidef.isHermitian
  have hspec := eigenUnitary_spectral hH
  let U := eigenUnitary hH
  have hUl := eigenUnitary_conjTranspose_mul hH
  have htr1 : ∑ i : Fin d, hH.eigenvalues i = 1 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [ω.trace_one, Complex.one_re] at h
    simpa [Complex.re_sum] using h.symm
  have htr2 : (ω.mat * ω.mat).trace.re = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 := by
    have hsq : ω.mat * ω.mat = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
      conv_lhs => rw [hspec]
      calc U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
            rw [hUl, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            apply congrArg (· * Uᴴ); apply congrArg (U * ·)
            ext i k; by_cases hik : i = k
            · subst hik; simp [sq]
            · simp [hik]
    rw [hsq, Matrix.trace_mul_cycle, hUl, Matrix.one_mul, Matrix.trace_diagonal]
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hS : matEntropy ω.mat = ∑ i : Fin d, negPLogP (hH.eigenvalues i) :=
    matEntropy_eq_sum_of_unitary_diag hUl (eigenUnitary_mul_conjTranspose hH) hH.eigenvalues hspec
  have hpt : ∀ i : Fin d, (hH.eigenvalues i * (1 - hH.eigenvalues i)) / Real.log 2 ≤
      negPLogP (hH.eigenvalues i) := by
    intro i
    have hnn := ω.posSemidef.eigenvalues_nonneg i
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases h0 : hH.eigenvalues i = 0
    · simp [h0, negPLogP]
    · have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne hnn (Ne.symm h0)
      have hlog := Real.log_le_sub_one_of_pos hpos
      have hmul : hH.eigenvalues i * Real.log (hH.eigenvalues i) ≤
          hH.eigenvalues i * (hH.eigenvalues i - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      unfold negPLogP log2
      rw [if_neg (not_le.mpr hpos), div_le_iff₀ hlog2]
      have hdiv : -hH.eigenvalues i * (Real.log (hH.eigenvalues i) / Real.log 2) * Real.log 2 =
          -(hH.eigenvalues i * Real.log (hH.eigenvalues i)) := by
        field_simp [ne_of_gt hlog2]
      rw [hdiv]
      linarith
  rw [hS, htr2]
  have hsum_eq : (1 - ∑ i : Fin d, (hH.eigenvalues i) ^ 2) / Real.log 2 =
      ∑ i : Fin d, (hH.eigenvalues i * (1 - hH.eigenvalues i)) / Real.log 2 := by
    conv_lhs => rw [← htr1]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_eq]
  exact Finset.sum_le_sum fun i _ => hpt i

/-- Equality `S(ω) = log₂ d` holds if and only if `ω = (1/d) • I_d`. -/
lemma matEntropy_eq_log2_iff {d : ℕ} (hd : 0 < d) (ω : DensityMatrix d) :
    matEntropy ω.mat = log2 (d : ℝ) ↔ ω.mat = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hH := ω.posSemidef.isHermitian
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have htr1 : ∑ i : Fin d, hH.eigenvalues i = 1 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [ω.trace_one, Complex.one_re] at h
    simpa [Complex.re_sum] using h.symm
  constructor
  · intro hS
    rw [matEntropy_eq_sum_of_unitary_diag (eigenUnitary_conjTranspose_mul hH)
      (eigenUnitary_mul_conjTranspose hH) hH.eigenvalues (eigenUnitary_spectral hH)] at hS
    -- Show `∑_i (μ_i * log (d * μ_i) - (μ_i - 1/d)) = 0` with each term `≥ 0`
    let term : Fin d → ℝ := fun i =>
      if hH.eigenvalues i = 0 then (d : ℝ)⁻¹
      else hH.eigenvalues i * Real.log ((d : ℝ) * hH.eigenvalues i) - (hH.eigenvalues i - (d : ℝ)⁻¹)
    have hterm_nn : ∀ i : Fin d, 0 ≤ term i := by
      intro i
      dsimp only [term]
      by_cases h0 : hH.eigenvalues i = 0
      · rw [if_pos h0]; exact inv_nonneg.mpr (le_of_lt hdR)
      · rw [if_neg h0]
        have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (ω.posSemidef.eigenvalues_nonneg i) (Ne.symm h0)
        have hx : 0 < ((d : ℝ) * hH.eigenvalues i)⁻¹ := inv_pos.mpr (mul_pos hdR hpos)
        have hlog := Real.log_le_sub_one_of_pos hx
        rw [Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
        have hcancel : hH.eigenvalues i * (((d : ℝ) * hH.eigenvalues i)⁻¹ - 1) =
            (d : ℝ)⁻¹ - hH.eigenvalues i := by
          field_simp [ne_of_gt hdR, ne_of_gt hpos]
        linarith
    have hterm_sum : ∑ i : Fin d, term i = 0 := by
      have h1 : ∀ i : Fin d,
          term i = -Real.log 2 * negPLogP (hH.eigenvalues i) +
            hH.eigenvalues i * Real.log (d : ℝ) - hH.eigenvalues i + (d : ℝ)⁻¹ := by
        intro i
        dsimp only [term]
        by_cases h0 : hH.eigenvalues i = 0
        · rw [if_pos h0, h0]; simp [negPLogP]
        · rw [if_neg h0]
          have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (ω.posSemidef.eigenvalues_nonneg i) (Ne.symm h0)
          unfold negPLogP log2
          rw [if_neg (not_le.mpr hpos), Real.log_mul (ne_of_gt hdR) (ne_of_gt hpos)]
          field_simp [ne_of_gt hlog2]; ring
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hS, htr1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (ne_of_gt hdR)]
      unfold log2
      field_simp [ne_of_gt hlog2]; ring
    have heig : ∀ i : Fin d, hH.eigenvalues i = (d : ℝ)⁻¹ := by
      intro i
      have hti : term i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm_nn k).mp hterm_sum i (Finset.mem_univ i)
      dsimp only [term] at hti
      by_cases h0 : hH.eigenvalues i = 0
      · rw [if_pos h0] at hti; exact absurd hti (ne_of_gt (inv_pos.mpr hdR))
      · rw [if_neg h0] at hti
        have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (ω.posSemidef.eigenvalues_nonneg i) (Ne.symm h0)
        have hx : 0 < ((d : ℝ) * hH.eigenvalues i)⁻¹ := inv_pos.mpr (mul_pos hdR hpos)
        by_contra hne
        have hxne : ((d : ℝ) * hH.eigenvalues i)⁻¹ ≠ 1 := by
          intro heq
          apply hne
          have hmul : (d : ℝ) * hH.eigenvalues i = 1 := inv_eq_one.mp heq
          field_simp [ne_of_gt hdR]; linarith
        have hlt := Real.log_lt_sub_one_of_pos hx hxne
        rw [Real.log_inv] at hlt
        have hmul := mul_lt_mul_of_pos_left hlt hpos
        have hcancel : hH.eigenvalues i * (((d : ℝ) * hH.eigenvalues i)⁻¹ - 1) =
            (d : ℝ)⁻¹ - hH.eigenvalues i := by
          field_simp [ne_of_gt hdR, ne_of_gt hpos]
        linarith
    rw [eigenUnitary_spectral hH]
    have hdiag : Matrix.diagonal (fun i : Fin d => (hH.eigenvalues i : ℂ)) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      simp_rw [heig]
      rw [← Matrix.smul_one_eq_diagonal]
    rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, eigenUnitary_mul_conjTranspose hH]
  · intro hmat
    rw [hmat, Matrix.smul_one_eq_diagonal]
    rw [matEntropy_diag_real (fun _ => (d : ℝ)⁻¹)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, negPLogP,
      if_neg (not_le.mpr (inv_pos.mpr hdR)), log2, Real.log_inv]
    field_simp [ne_of_gt hdR, ne_of_gt hlog2]

/-! ### Holevo Capacity `χ(D_p) = 1` and Unitary Equivalence -/

lemma dephasingChannel_holevoCap (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    holevoCap (dephasingChannel p hp0 hp1) = 1 := by
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, 1, ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, fun _ => maxMixedState 2 (by norm_num), ?_⟩
      simp [holevoEnsemble]
    · rintro r ⟨m, P, σ, rfl⟩
      unfold holevoEnsemble; dsimp only
      have havg_pos : (∑ x : Fin m, (P.pmf x : ℂ) • (dephasingChannel p hp0 hp1).applyMat (σ x).mat).PosSemidef :=
        posSemidef_finset_sum _ fun x _ =>
          (applyMat_posSemidef _ (σ x).posSemidef).smul (Complex.zero_le_real.mpr (P.nonneg x))
      have havg_tr : (∑ x : Fin m, (P.pmf x : ℂ) • (dephasingChannel p hp0 hp1).applyMat (σ x).mat).trace = 1 := by
        rw [Matrix.trace_sum]
        simp_rw [Matrix.trace_smul, applyMat_trace, smul_eq_mul, (σ _).trace_one, mul_one,
          ← Complex.ofReal_sum, P.sum_one, Complex.ofReal_one]
      have h1 := matEntropy_le_log2_of_posSemidef_trace_one havg_pos havg_tr (by norm_num)
      have hlog2 : log2 ((2 : ℕ) : ℝ) = 1 := by
        unfold log2; rw [Nat.cast_ofNat]; exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
      have h2 : 0 ≤ ∑ x : Fin m, P.pmf x * matEntropy ((dephasingChannel p hp0 hp1).applyMat (σ x).mat) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x)
          (matEntropy_nonneg_of_posSemidef_trace_one (applyMat_posSemidef _ (σ x).posSemidef)
            (by rw [applyMat_trace, (σ x).trace_one]))
      linarith
  · -- Lower bound via `{1/2 |0⟩⟨0|, 1/2 |1⟩⟨1|}`
    let P2 : ProbDist (Fin 2) :=
      { pmf := fun _ => 1 / 2
        nonneg := fun _ => by norm_num
        sum_one := by norm_num [Fin.sum_univ_two] }
    let e0 : Fin 2 → ℂ := ![1, 0]
    let e1 : Fin 2 → ℂ := ![0, 1]
    let σ2 : Fin 2 → DensityMatrix 2 := fun s =>
      if s = 0 then
        { mat := ketBra e0 e0
          posSemidef := ketBra_posSemidef e0
          trace_one := by simp [ketBra_trace, e0, Fin.sum_univ_two] }
      else
        { mat := ketBra e1 e1
          posSemidef := ketBra_posSemidef e1
          trace_one := by simp [ketBra_trace, e1, Fin.sum_univ_two] }
    have hfix0 : (dephasingChannel p hp0 hp1).applyMat (σ2 0).mat = Matrix.diagonal ![(1 : ℂ), 0] := by
      rw [dephasingChannel_apply]
      ext i k; fin_cases i <;> fin_cases k <;>
        (dsimp [σ2, ketBra, e0, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num [Complex.ofReal_sub])
    have hfix1 : (dephasingChannel p hp0 hp1).applyMat (σ2 1).mat = Matrix.diagonal ![(0 : ℂ), 1] := by
      rw [dephasingChannel_apply]
      ext i k; fin_cases i <;> fin_cases k <;>
        (dsimp [σ2, ketBra, e1, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num [Complex.ofReal_sub])
    have hS0 : matEntropy ((dephasingChannel p hp0 hp1).applyMat (σ2 0).mat) = 0 := by
      rw [hfix0]
      have : Matrix.diagonal ![(1 : ℂ), 0] = Matrix.diagonal (fun i : Fin 2 => ((![(1 : ℝ), 0] i : ℝ) : ℂ)) := by
        ext i k; fin_cases i <;> fin_cases k <;> simp
      rw [this, matEntropy_diag_real]
      simp [Fin.sum_univ_two, negPLogP, log2]
    have hS1 : matEntropy ((dephasingChannel p hp0 hp1).applyMat (σ2 1).mat) = 0 := by
      rw [hfix1]
      have : Matrix.diagonal ![(0 : ℂ), 1] = Matrix.diagonal (fun i : Fin 2 => ((![(0 : ℝ), 1] i : ℝ) : ℂ)) := by
        ext i k; fin_cases i <;> fin_cases k <;> simp
      rw [this, matEntropy_diag_real]
      simp [Fin.sum_univ_two, negPLogP, log2]
    have havg : ∑ x : Fin 2, (P2.pmf x : ℂ) • (dephasingChannel p hp0 hp1).applyMat (σ2 x).mat =
        Matrix.diagonal (fun _ : Fin 2 => (((1 / 2 : ℝ) : ℝ) : ℂ)) := by
      rw [Fin.sum_univ_two, hfix0, hfix1]
      ext i k; fin_cases i <;> fin_cases k <;> simp [P2]
    have hSavg : matEntropy (∑ x : Fin 2, (P2.pmf x : ℂ) • (dephasingChannel p hp0 hp1).applyMat (σ2 x).mat) = 1 := by
      rw [havg, matEntropy_diag_real]
      have hlog : log2 (1 / 2 : ℝ) = -1 := by
        rw [log2, one_div, Real.log_inv, neg_div, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
      simp only [Fin.sum_univ_two, negPLogP, if_neg (show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num), hlog]
      ring
    have hle := holevoEnsemble_le_holevoCap (dephasingChannel p hp0 hp1) (by norm_num) P2 σ2
    unfold holevoEnsemble at hle; dsimp only at hle
    rw [hSavg, Fin.sum_univ_two, hS0, hS1] at hle
    linarith

/-! ### Pointwise Dephasing Entropy Lower Bound (eq. `eq:dephasing-pointwise`) -/

/-- Pointwise bound for `D_p^{⊗ n}`:
`S(D_p^{⊗ n}(ρ)) ≥ (4 p (1 - p) / ln 2) * (1 - ∑_a (ρ_{aa})²) ≥ (8 p (1 - p) / ln 2) * det(ρ_j)`. -/
lemma dephasing_pointwise_bound {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (ρ : DensityMatrix (2 ^ n)) (j : Fin n) :
    (8 * p * (1 - p) / Real.log 2) * (singleSiteMarginal ρ j).mat.det.re ≤
      matEntropy (channelPowerApply (dephasingChannel p (le_of_lt hp0) (by linarith)) n ρ.mat) := by
  let Dp := dephasingChannel p (le_of_lt hp0) (by linarith)
  let ω : DensityMatrix (2 ^ n) :=
    { mat := channelPowerApply Dp n ρ.mat
      posSemidef := channelPowerApply_posSemidef Dp ρ.posSemidef
      trace_one := by rw [channelPowerApply_trace, ρ.trace_one] }
  have hlin := matEntropy_ge_linear_entropy ω
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4p_pos : 0 < 4 * p * (1 - p) := by nlinarith
  have h4p_le1 : 4 * p * (1 - p) ≤ 1 := by nlinarith
  -- Compute `Re Tr(ω²)` and `Re Tr(ρ²)` entrywise
  have htr_sq : ∀ (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), M.IsHermitian →
      (M * M).trace.re = ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), Complex.normSq (M a b) := by
    intro M hM
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hba : M b a = star (M a b) := by
      have := congrArg (fun K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => K b a) hM.eq
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hba, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hdiag_real : ∀ a : Fin (2 ^ n),
      Complex.normSq (ρ.mat a a) = ((ρ.mat a a).re) ^ 2 := by
    intro a
    have him : (ρ.mat a a).im = 0 := by
      have := congrArg (fun K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => (K a a).im) ρ.posSemidef.isHermitian.eq
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
      linarith
    simp [Complex.normSq_apply, him, sq]
  have hdiag_nn : ∀ a : Fin (2 ^ n), 0 ≤ (ρ.mat a a).re := fun a =>
    (Complex.nonneg_iff.mp (ρ.posSemidef.diag_nonneg (i := a))).1
  have htr_ρ2_le : (ρ.mat * ρ.mat).trace.re ≤ 1 := by
    have hH := ρ.posSemidef.isHermitian
    have htr1 : ∑ i : Fin (2 ^ n), hH.eigenvalues i = 1 := by
      have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
      rw [ρ.trace_one, Complex.one_re] at h
      simpa [Complex.re_sum] using h.symm
    have htr2 : (ρ.mat * ρ.mat).trace.re = ∑ i : Fin (2 ^ n), (hH.eigenvalues i) ^ 2 := by
      let U := eigenUnitary hH
      have hUl := eigenUnitary_conjTranspose_mul hH
      have hsq : ρ.mat * ρ.mat = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
        conv_lhs => rw [eigenUnitary_spectral hH]
        calc U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
              rw [hUl, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              apply congrArg (· * Uᴴ); apply congrArg (U * ·)
              ext i k; by_cases hik : i = k
              · subst hik; simp [sq]
              · simp [hik]
      rw [hsq, Matrix.trace_mul_cycle, hUl, Matrix.one_mul, Matrix.trace_diagonal]
      simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [htr2]
    have hle1 : ∀ i : Fin (2 ^ n), hH.eigenvalues i ≤ 1 := fun i => by
      have := Finset.single_le_sum (fun k _ => ρ.posSemidef.eigenvalues_nonneg k) (Finset.mem_univ i)
      linarith
    calc ∑ i : Fin (2 ^ n), (hH.eigenvalues i) ^ 2
        ≤ ∑ i : Fin (2 ^ n), hH.eigenvalues i := Finset.sum_le_sum fun i _ => by
          have := ρ.posSemidef.eigenvalues_nonneg i; have := hle1 i; nlinarith
      _ = 1 := htr1
  -- Step 1: `1 - Tr(ω²) ≥ 4 p (1 - p) (1 - ∑_a (ρ_{aa})²)`
  have hω_sq_le : (ω.mat * ω.mat).trace.re ≤
      ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 +
      (1 - 4 * p * (1 - p)) * ((ρ.mat * ρ.mat).trace.re - ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2) := by
    rw [htr_sq ω.mat ω.posSemidef.isHermitian, htr_sq ρ.mat ρ.posSemidef.isHermitian]
    have hsplit : ∀ (F : Fin (2 ^ n) → Fin (2 ^ n) → ℝ),
        ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), F a b =
        ∑ a : Fin (2 ^ n), F a a + ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), if a = b then 0 else F a b := by
      intro F
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun b hb => (if_neg (Ne.symm (Finset.mem_erase.mp hb).1)).symm
    rw [hsplit (fun a b => Complex.normSq (ω.mat a b)), hsplit (fun a b => Complex.normSq (ρ.mat a b))]
    have hdiag_eq : ∑ a : Fin (2 ^ n), Complex.normSq (ω.mat a a) =
        ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change Complex.normSq (channelPowerApply Dp n ρ.mat a a) = _
      rw [dephasingChannel_power_apply, hammingDist_self, pow_zero, Complex.ofReal_one, one_mul, hdiag_real]
    have hdiag_ρ : ∑ a : Fin (2 ^ n), Complex.normSq (ρ.mat a a) =
        ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 :=
      Finset.sum_congr rfl fun a _ => hdiag_real a
    rw [hdiag_eq, hdiag_ρ, add_sub_cancel_left]
    gcongr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [if_neg hab]
      change Complex.normSq (channelPowerApply Dp n ρ.mat a b) ≤ _
      rw [dephasingChannel_power_apply, map_mul, Complex.normSq_ofReal]
      have hd1 : 1 ≤ hammingDist n a b := hammingDist_pos_of_ne hab
      have h12p_nn : 0 ≤ 1 - 2 * p := by linarith
      have h12p_le1 : 1 - 2 * p ≤ 1 := by linarith
      have hpow_le : (1 - 2 * p) ^ hammingDist n a b ≤ 1 - 2 * p := by
        calc (1 - 2 * p) ^ hammingDist n a b
            ≤ (1 - 2 * p) ^ 1 := pow_le_pow_of_le_one h12p_nn h12p_le1 hd1
          _ = 1 - 2 * p := pow_one _
      have hsq_le : (1 - 2 * p) ^ hammingDist n a b * (1 - 2 * p) ^ hammingDist n a b ≤
          1 - 4 * p * (1 - p) := by
        have hnn : 0 ≤ (1 - 2 * p) ^ hammingDist n a b := pow_nonneg h12p_nn _
        nlinarith
      exact mul_le_mul_of_nonneg_right hsq_le (Complex.normSq_nonneg _)
  have hdiag_bound : 4 * p * (1 - p) * (1 - ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2) ≤
      1 - (ω.mat * ω.mat).trace.re := by
    nlinarith
  -- Step 2: `1 - ∑_a (ρ_{aa})² ≥ 2 * det(ρ_j)`
  let q0 : ℝ := ((singleSiteMarginal ρ j).mat 0 0).re
  let q1 : ℝ := ((singleSiteMarginal ρ j).mat 1 1).re
  have hq0_eq : q0 = ∑ a : Fin (2 ^ n), if bitOfIdx n a j = 0 then (ρ.mat a a).re else 0 := by
    change (singleSiteMarginalMat ρ.mat j 0 0).re = _
    rw [singleSiteMarginalMat_diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have hq1_eq : q1 = ∑ a : Fin (2 ^ n), if bitOfIdx n a j = 1 then (ρ.mat a a).re else 0 := by
    change (singleSiteMarginalMat ρ.mat j 1 1).re = _
    rw [singleSiteMarginalMat_diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have hq_sum : q0 + q1 = 1 := by
    have htr := congrArg Complex.re (singleSiteMarginal ρ j).trace_one
    simpa [q0, q1, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  have hsum_sq_le : ∀ {S : Finset (Fin (2 ^ n))} (f : Fin (2 ^ n) → ℝ),
      (∀ x ∈ S, 0 ≤ f x) → ∑ x ∈ S, (f x) ^ 2 ≤ (∑ x ∈ S, f x) ^ 2 := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have h1 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have h2 : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have h3 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
      nlinarith
  have hsplit_diag : ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 ≤ q0 ^ 2 + q1 ^ 2 := by
    have hpart : ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 =
        (∑ a : Fin (2 ^ n), (if bitOfIdx n a j = 0 then (ρ.mat a a).re else 0) ^ 2) +
        (∑ a : Fin (2 ^ n), (if bitOfIdx n a j = 1 then (ρ.mat a a).re else 0) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h01 : bitOfIdx n a j = 0 ∨ bitOfIdx n a j = 1 := by
        generalize bitOfIdx n a j = u; fin_cases u <;> simp
      rcases h01 with h | h <;> simp [h]
    rw [hpart, hq0_eq, hq1_eq]
    exact add_le_add
      (hsum_sq_le _ fun a _ => by split_ifs <;> [exact hdiag_nn a; exact le_rfl])
      (hsum_sq_le _ fun a _ => by split_ifs <;> [exact hdiag_nn a; exact le_rfl])
  have hdet_le : 2 * (singleSiteMarginal ρ j).mat.det.re ≤ 1 - ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 := by
    have hH := (singleSiteMarginal ρ j).posSemidef.isHermitian
    have h00_im : ((singleSiteMarginal ρ j).mat 0 0).im = 0 := by
      have := congrArg (fun K : Matrix (Fin 2) (Fin 2) ℂ => (K 0 0).im) hH.eq
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
    have h11_im : ((singleSiteMarginal ρ j).mat 1 1).im = 0 := by
      have := congrArg (fun K : Matrix (Fin 2) (Fin 2) ℂ => (K 1 1).im) hH.eq
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
    have h10 : (singleSiteMarginal ρ j).mat 1 0 = star ((singleSiteMarginal ρ j).mat 0 1) := by
      have := congrArg (fun K : Matrix (Fin 2) (Fin 2) ℂ => K 1 0) hH.eq
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hdet_eq : (singleSiteMarginal ρ j).mat.det.re =
        q0 * q1 - Complex.normSq ((singleSiteMarginal ρ j).mat 0 1) := by
      rw [Matrix.det_fin_two, h10, Complex.sub_re, Complex.mul_re, h00_im, h11_im,
        Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      ring
    have hnsq := Complex.normSq_nonneg ((singleSiteMarginal ρ j).mat 0 1)
    nlinarith
  -- Combine Steps 1, 2, and linear entropy bound
  have hcomb : (8 * p * (1 - p) / Real.log 2) * (singleSiteMarginal ρ j).mat.det.re ≤
      (1 - (ω.mat * ω.mat).trace.re) / Real.log 2 := by
    have hnum : 8 * p * (1 - p) * (singleSiteMarginal ρ j).mat.det.re ≤ 1 - (ω.mat * ω.mat).trace.re := by
      nlinarith
    have := div_le_div_of_nonneg_right hnum (le_of_lt hlog2)
    linarith [show (8 * p * (1 - p) / Real.log 2) * (singleSiteMarginal ρ j).mat.det.re =
      (8 * p * (1 - p) * (singleSiteMarginal ρ j).mat.det.re) / Real.log 2 by ring]
  exact hcomb.trans hlin

/-- Equality case of the pointwise bound: for `p ∈ (0, 1/2]`,
`S(D_p^{⊗ n}(ρ)) = 0` iff `ρ = |a*⟩⟨a*|` for some computational-basis state `a* : Fin (2 ^ n)`. -/
lemma dephasing_entropy_eq_zero_iff {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (ρ : DensityMatrix (2 ^ n)) :
    matEntropy (channelPowerApply (dephasingChannel p (le_of_lt hp0) (by linarith)) n ρ.mat) = 0 ↔
      ∃ a : Fin (2 ^ n), ρ.mat = Matrix.single a a (1 : ℂ) := by
  let Dp := dephasingChannel p (le_of_lt hp0) (by linarith)
  constructor
  · intro hS0
    let ω : DensityMatrix (2 ^ n) :=
      { mat := channelPowerApply Dp n ρ.mat
        posSemidef := channelPowerApply_posSemidef Dp ρ.posSemidef
        trace_one := by rw [channelPowerApply_trace, ρ.trace_one] }
    have hlin := matEntropy_ge_linear_entropy ω
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4p_pos : 0 < 4 * p * (1 - p) := by nlinarith
    have h4p_le1 : 4 * p * (1 - p) ≤ 1 := by nlinarith
    have htr_ω2 : 1 ≤ (ω.mat * ω.mat).trace.re := by
      have h1 : (1 - (ω.mat * ω.mat).trace.re) / Real.log 2 ≤ 0 := hlin.trans (le_of_eq hS0)
      have h2 := (div_le_iff₀ hlog2).mp h1
      linarith
    -- Repeat the `1 - Tr(ω²) ≥ 4 p(1-p)(1 - ∑ (ρ_{aa})²)` bound to get `∑ (ρ_{aa})² = 1`
    have hdiag_nn : ∀ a : Fin (2 ^ n), 0 ≤ (ρ.mat a a).re := fun a =>
      (Complex.nonneg_iff.mp (ρ.posSemidef.diag_nonneg (i := a))).1
    have htr1 : ∑ a : Fin (2 ^ n), (ρ.mat a a).re = 1 := by
      have h := congrArg Complex.re ρ.trace_one
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
    have hdiag_le1 : ∀ a : Fin (2 ^ n), (ρ.mat a a).re ≤ 1 := fun a => by
      have := Finset.single_le_sum (fun k _ => hdiag_nn k) (Finset.mem_univ a)
      linarith
    -- Also `Tr(ω²) ≤ ∑_a (ρ_{aa})² + (1 - 4p(1-p))(1 - ∑_a (ρ_{aa})²)`
    have htr_sq : ∀ (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), M.IsHermitian →
        (M * M).trace.re = ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), Complex.normSq (M a b) := by
      intro M hM
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : M b a = star (M a b) := by
        have := congrArg (fun K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => K b a) hM.eq
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hba, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hdiag_real : ∀ a : Fin (2 ^ n), Complex.normSq (ρ.mat a a) = ((ρ.mat a a).re) ^ 2 := by
      intro a
      have him : (ρ.mat a a).im = 0 := by
        have := congrArg (fun K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => (K a a).im) ρ.posSemidef.isHermitian.eq
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
      simp [Complex.normSq_apply, him, sq]
    have htr_ρ2_le : (ρ.mat * ρ.mat).trace.re ≤ 1 := by
      have hH := ρ.posSemidef.isHermitian
      have htrE : ∑ i : Fin (2 ^ n), hH.eigenvalues i = 1 := by
        have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
        rw [ρ.trace_one, Complex.one_re] at h
        simpa [Complex.re_sum] using h.symm
      have htr2 : (ρ.mat * ρ.mat).trace.re = ∑ i : Fin (2 ^ n), (hH.eigenvalues i) ^ 2 := by
        let U := eigenUnitary hH
        have hUl := eigenUnitary_conjTranspose_mul hH
        have hsq : ρ.mat * ρ.mat = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
          conv_lhs => rw [eigenUnitary_spectral hH]
          calc U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
                (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
              = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
                  Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
                rw [hUl, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                apply congrArg (· * Uᴴ); apply congrArg (U * ·)
                ext i k; by_cases hik : i = k
                · subst hik; simp [sq]
                · simp [hik]
        rw [hsq, Matrix.trace_mul_cycle, hUl, Matrix.one_mul, Matrix.trace_diagonal]
        simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [htr2]
      calc ∑ i : Fin (2 ^ n), (hH.eigenvalues i) ^ 2
          ≤ ∑ i : Fin (2 ^ n), hH.eigenvalues i := Finset.sum_le_sum fun i _ => by
            have h0 := ρ.posSemidef.eigenvalues_nonneg i
            have h1 : hH.eigenvalues i ≤ 1 := by
              have := Finset.single_le_sum (fun k _ => ρ.posSemidef.eigenvalues_nonneg k) (Finset.mem_univ i)
              linarith
            nlinarith
        _ = 1 := htrE
    have hω_sq_le : (ω.mat * ω.mat).trace.re ≤
        ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 +
        (1 - 4 * p * (1 - p)) * ((ρ.mat * ρ.mat).trace.re - ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2) := by
      rw [htr_sq ω.mat ω.posSemidef.isHermitian, htr_sq ρ.mat ρ.posSemidef.isHermitian]
      have hsplit : ∀ (F : Fin (2 ^ n) → Fin (2 ^ n) → ℝ),
          ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), F a b =
          ∑ a : Fin (2 ^ n), F a a + ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), if a = b then 0 else F a b := by
        intro F
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl, zero_add]
        refine Finset.sum_congr rfl fun b hb => (if_neg (Ne.symm (Finset.mem_erase.mp hb).1)).symm
      rw [hsplit (fun a b => Complex.normSq (ω.mat a b)), hsplit (fun a b => Complex.normSq (ρ.mat a b))]
      have hdiag_eq : ∑ a : Fin (2 ^ n), Complex.normSq (ω.mat a a) =
          ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        change Complex.normSq (channelPowerApply Dp n ρ.mat a a) = _
        rw [dephasingChannel_power_apply, hammingDist_self, pow_zero, Complex.ofReal_one, one_mul, hdiag_real]
      have hdiag_ρ : ∑ a : Fin (2 ^ n), Complex.normSq (ρ.mat a a) =
          ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 :=
        Finset.sum_congr rfl fun a _ => hdiag_real a
      rw [hdiag_eq, hdiag_ρ, add_sub_cancel_left]
      gcongr
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
      by_cases hab : a = b
      · simp [hab]
      · simp only [if_neg hab]
        change Complex.normSq (channelPowerApply Dp n ρ.mat a b) ≤ _
        rw [dephasingChannel_power_apply, map_mul, Complex.normSq_ofReal]
        have hd1 : 1 ≤ hammingDist n a b := hammingDist_pos_of_ne hab
        have h12p_nn : 0 ≤ 1 - 2 * p := by linarith
        have hpow_le : (1 - 2 * p) ^ hammingDist n a b ≤ 1 - 2 * p := by
          calc (1 - 2 * p) ^ hammingDist n a b
              ≤ (1 - 2 * p) ^ 1 := pow_le_pow_of_le_one h12p_nn (by linarith) hd1
            _ = 1 - 2 * p := pow_one _
        have hsq_le : (1 - 2 * p) ^ hammingDist n a b * (1 - 2 * p) ^ hammingDist n a b ≤
            1 - 4 * p * (1 - p) := by
          have hnn : 0 ≤ (1 - 2 * p) ^ hammingDist n a b := pow_nonneg h12p_nn _
          nlinarith
        exact mul_le_mul_of_nonneg_right hsq_le (Complex.normSq_nonneg _)
    have hsum_sq_eq : ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 = 1 := by
      have hle : ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2 ≤ 1 := by
        calc ∑ a : Fin (2 ^ n), ((ρ.mat a a).re) ^ 2
            ≤ ∑ a : Fin (2 ^ n), (ρ.mat a a).re := Finset.sum_le_sum fun a _ => by
              have := hdiag_nn a; have := hdiag_le1 a; nlinarith
          _ = 1 := htr1
      nlinarith
    have h01 : ∀ a : Fin (2 ^ n), (ρ.mat a a).re = 0 ∨ (ρ.mat a a).re = 1 := by
      have hdiff : ∑ a : Fin (2 ^ n), ((ρ.mat a a).re - ((ρ.mat a a).re) ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, htr1, hsum_sq_eq, sub_self]
      intro a
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
        have := hdiag_nn k; have := hdiag_le1 k; nlinarith).mp hdiff a (Finset.mem_univ a)
      rcases mul_eq_zero.mp (show (ρ.mat a a).re * (1 - (ρ.mat a a).re) = 0 by linarith) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hex : ∃ a : Fin (2 ^ n), (ρ.mat a a).re = 1 := by
      by_contra h
      push Not at h
      have hall0 : ∀ a : Fin (2 ^ n), (ρ.mat a a).re = 0 := fun a =>
        (h01 a).resolve_right (h a)
      simp [hall0] at htr1
    rcases hex with ⟨aStar, haStar⟩
    refine ⟨aStar, ?_⟩
    have hother : ∀ a : Fin (2 ^ n), a ≠ aStar → (ρ.mat a a).re = 0 := by
      intro a ha
      have hsum_le : (ρ.mat a a).re + (ρ.mat aStar aStar).re ≤ 1 := by
        have hpair : ∑ x ∈ ({a, aStar} : Finset (Fin (2 ^ n))), (ρ.mat x x).re ≤
            ∑ x : Fin (2 ^ n), (ρ.mat x x).re :=
          Finset.sum_le_univ_sum_of_nonneg hdiag_nn
        rw [Finset.sum_pair ha, htr1] at hpair; exact hpair
      linarith [hdiag_nn a]
    -- Show `ρ.mat = Matrix.single aStar aStar 1` using positivity `|ρ_{ab}|² ≤ ρ_{aa} ρ_{bb}`
    have hdiag_im : ∀ a : Fin (2 ^ n), (ρ.mat a a).im = 0 := fun a => by
      have := congrArg (fun K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => (K a a).im) ρ.posSemidef.isHermitian.eq
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
    have hoff0 : ∀ a b : Fin (2 ^ n), a ≠ b → ρ.mat a b = 0 := by
      intro a b hab
      -- At least one of `a, b` is `≠ aStar`, so its diagonal entry is `0`
      have hdiag0 : (ρ.mat a a).re = 0 ∨ (ρ.mat b b).re = 0 := by
        by_cases ha : a = aStar
        · right; exact hother b (fun h => hab (ha.trans h.symm))
        · left; exact hother a ha
      -- By `2 × 2` principal minor of `ρ ≥ 0`: `|ρ_{ab}|² ≤ ρ_{aa} ρ_{bb} = 0`
      by_contra hne
      have hv : ∀ t : ℂ, 0 ≤ (star (fun x : Fin (2 ^ n) => if x = a then (1 : ℂ) else if x = b then t else 0) ⬝ᵥ
          ρ.mat.mulVec (fun x : Fin (2 ^ n) => if x = a then (1 : ℂ) else if x = b then t else 0)).re := fun t =>
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 _)).1
      have hquad : ∀ t : ℂ,
          (star (fun x : Fin (2 ^ n) => if x = a then (1 : ℂ) else if x = b then t else 0) ⬝ᵥ
            ρ.mat.mulVec (fun x : Fin (2 ^ n) => if x = a then (1 : ℂ) else if x = b then t else 0)) =
          ρ.mat a a + t * ρ.mat a b + star t * ρ.mat b a + star t * t * ρ.mat b b := by
        intro t
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        have hsum2 : ∀ F : Fin (2 ^ n) → ℂ,
            (∑ x : Fin (2 ^ n), (if x = a then (1 : ℂ) else if x = b then star t else 0) * F x) =
            F a + star t * F b := by
          intro F
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
              (if x = a then (1 : ℂ) else if x = b then star t else 0) * F x = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have hxb := (Finset.mem_erase.mp hx).1
              have hxa := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [hxa, hxb]
          rw [hrest, add_zero, if_pos rfl, one_mul, if_neg hab.symm, if_pos rfl]
        have hstar : ∀ x : Fin (2 ^ n),
            star (if x = a then (1 : ℂ) else if x = b then t else 0) =
            if x = a then (1 : ℂ) else if x = b then star t else 0 := fun x => by
          split_ifs <;> simp
        simp_rw [hstar, hsum2]
        have hinner : ∀ u : Fin (2 ^ n),
            (∑ y : Fin (2 ^ n), ρ.mat u y * (if y = a then (1 : ℂ) else if y = b then t else 0)) =
            ρ.mat u a + ρ.mat u b * t := by
          intro u
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          have hrest : ∑ y ∈ (Finset.univ.erase a).erase b,
              ρ.mat u y * (if y = a then (1 : ℂ) else if y = b then t else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by
              have hyb := (Finset.mem_erase.mp hy).1
              have hya := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
              simp [hya, hyb]
          rw [hrest, add_zero, if_pos rfl, mul_one, if_neg hab.symm, if_pos rfl]
        rw [hinner a, hinner b]; ring
      have hba : ρ.mat b a = star (ρ.mat a b) := by
        have := congrArg (fun K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => K b a) ρ.posSemidef.isHermitian.eq
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hnsq_pos : 0 < Complex.normSq (ρ.mat a b) := Complex.normSq_pos.mpr hne
      rcases hdiag0 with ha0 | hb0
      · -- `ρ_{aa} = 0`: pick `r = 1 / (ρ_{bb}.re + 1)`
        let r : ℝ := 1 / ((ρ.mat b b).re + 1)
        have hr_pos : 0 < r := div_pos one_pos (by linarith [hdiag_nn b])
        have h := hv ((-(r : ℂ)) * star (ρ.mat a b))
        rw [hquad, hba] at h
        have h1 : ((-(r : ℂ)) * star (ρ.mat a b) * ρ.mat a b).re = -r * Complex.normSq (ρ.mat a b) := by
          have : (-(r : ℂ)) * star (ρ.mat a b) * ρ.mat a b = (-(r : ℂ)) * (ρ.mat a b * star (ρ.mat a b)) := by ring
          rw [this, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        have h2 : (star ((-(r : ℂ)) * star (ρ.mat a b)) * star (ρ.mat a b)).re = -r * Complex.normSq (ρ.mat a b) := by
          have hst : star ((-(r : ℂ)) * star (ρ.mat a b)) = (-(r : ℂ)) * ρ.mat a b := by
            rw [star_mul', star_neg, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
          rw [hst, mul_assoc, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_neg,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        have h3 : (star ((-(r : ℂ)) * star (ρ.mat a b)) * ((-(r : ℂ)) * star (ρ.mat a b)) * ρ.mat b b).re =
            r ^ 2 * Complex.normSq (ρ.mat a b) * (ρ.mat b b).re := by
          have hmul : star ((-(r : ℂ)) * star (ρ.mat a b)) * ((-(r : ℂ)) * star (ρ.mat a b)) =
              ((r ^ 2 * Complex.normSq (ρ.mat a b) : ℝ) : ℂ) := by
            have hst : star ((-(r : ℂ)) * star (ρ.mat a b)) = (-(r : ℂ)) * ρ.mat a b := by
              rw [star_mul', star_neg, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
            rw [hst, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj]
            rw [Complex.star_def]; ring
          rw [hmul, Complex.re_ofReal_mul]
        simp only [Complex.add_re, ha0, h1, h2, h3] at h
        have hr_mul : r * ((ρ.mat b b).re + 1) = 1 :=
          div_mul_cancel₀ 1 (ne_of_gt (by linarith [hdiag_nn b]))
        have hrb_lt : r * (ρ.mat b b).re < 1 := by linarith
        nlinarith [mul_pos hr_pos hnsq_pos]
      · -- `ρ_{bb} = 0`: pick `r = (ρ_{aa}.re + 1) / normSq`
        let r : ℝ := ((ρ.mat a a).re + 1) / Complex.normSq (ρ.mat a b)
        have h := hv ((-(r : ℂ)) * star (ρ.mat a b))
        rw [hquad, hba] at h
        have h1 : ((-(r : ℂ)) * star (ρ.mat a b) * ρ.mat a b).re = -r * Complex.normSq (ρ.mat a b) := by
          have : (-(r : ℂ)) * star (ρ.mat a b) * ρ.mat a b = (-(r : ℂ)) * (ρ.mat a b * star (ρ.mat a b)) := by ring
          rw [this, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        have h2 : (star ((-(r : ℂ)) * star (ρ.mat a b)) * star (ρ.mat a b)).re = -r * Complex.normSq (ρ.mat a b) := by
          have hst : star ((-(r : ℂ)) * star (ρ.mat a b)) = (-(r : ℂ)) * ρ.mat a b := by
            rw [star_mul', star_neg, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
          rw [hst, mul_assoc, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_neg,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        have h3 : (star ((-(r : ℂ)) * star (ρ.mat a b)) * ((-(r : ℂ)) * star (ρ.mat a b)) * ρ.mat b b).re = 0 := by
          have hb_zero : ρ.mat b b = 0 := Complex.ext hb0 (hdiag_im b)
          rw [hb_zero, mul_zero, Complex.zero_re]
        simp only [Complex.add_re, h1, h2, h3] at h
        have hr_mul : r * Complex.normSq (ρ.mat a b) = (ρ.mat a a).re + 1 :=
          div_mul_cancel₀ _ (ne_of_gt hnsq_pos)
        linarith [hdiag_nn a]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = aStar
      · subst ha; rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩]; exact Complex.ext haStar (hdiag_im a)
      · rw [Matrix.single_apply, if_neg (fun h => ha h.1.symm)]; exact Complex.ext (hother a ha) (hdiag_im a)
    · rw [hoff0 a b hab, Matrix.single_apply]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hab
      · rfl
  · rintro ⟨aStar, haStar⟩
    have hfix : channelPowerApply Dp n ρ.mat = Matrix.diagonal (fun x : Fin (2 ^ n) => if x = aStar then (1 : ℂ) else 0) := by
      ext x y
      rw [dephasingChannel_power_apply, haStar, Matrix.single_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [hammingDist_self, pow_zero, Complex.ofReal_one, one_mul, if_pos rfl]
        by_cases hxa : x = aStar
        · subst hxa; simp
        · simp [hxa, Ne.symm hxa]
      · rw [if_neg hxy, if_neg (fun h => hxy (h.1.symm.trans h.2)), mul_zero]
    rw [hfix]
    have hreal : Matrix.diagonal (fun x : Fin (2 ^ n) => if x = aStar then (1 : ℂ) else 0) =
        Matrix.diagonal (fun x : Fin (2 ^ n) => ((if x = aStar then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
      ext x y; by_cases hxy : x = y
      · subst hxy; by_cases hxa : x = aStar <;> simp [hxa]
      · simp [hxy]
    rw [hreal, matEntropy_diag_real]
    exact Finset.sum_eq_zero fun x _ => by
      by_cases hxa : x = aStar <;> simp [hxa, negPLogP, log2]

/-! ### Unitary Conjugation Equivalence and Main Theorem 2 (`thm:dephasing`) -/

/-- Conjugation by `V^{\otimes n}` preserves single-site determinant `det(ρ_j)`. -/
private lemma singleSiteMarginal_conj_kronPower {n : ℕ}
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (ρ : DensityMatrix (2 ^ n)) (j : Fin n) :
    let Vn := kronPowerMat n (fun _ => V)
    let ρ' : DensityMatrix (2 ^ n) :=
      { mat := Vn * ρ.mat * Vnᴴ
        posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same Vn
        trace_one := by rw [Matrix.trace_mul_cycle, kronPowerMat_unitary V hVl, Matrix.one_mul, ρ.trace_one] }
    (singleSiteMarginal ρ' j).mat = V * (singleSiteMarginal ρ j).mat * Vᴴ := by
  intro Vn ρ'
  ext b₁ b₂
  simp only [singleSiteMarginal, singleSiteMarginalMat, ρ', Vn, Matrix.of_apply, Matrix.mul_apply,
    kronPowerMat_conjTranspose, kronPowerMat_apply]
  -- Expand LHS using `bitEquiv`
  have hrow : ∀ (x : {f : Fin n → Fin 2 // f j = 0}),
      (∑ u : Fin (2 ^ n),
        (∑ v : Fin (2 ^ n),
          (∏ k : Fin n, V (Function.update x.1 j b₁ k) (bitOfIdx n v k)) * ρ.mat v u) *
          ∏ k : Fin n, Vᴴ (bitOfIdx n u k) (Function.update x.1 j b₂ k)) =
      ∑ v : Fin (2 ^ n), ∑ u : Fin (2 ^ n),
        ρ.mat v u * (V b₁ (bitOfIdx n v j) * Vᴴ (bitOfIdx n u j) b₂) *
          ∏ k ∈ Finset.univ.erase j, V (x.1 k) (bitOfIdx n v k) * Vᴴ (bitOfIdx n u k) (x.1 k) := by
    intro x
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    have heq1 : ∏ k ∈ Finset.univ.erase j, V (Function.update x.1 j b₁ k) (bitOfIdx n v k) =
        ∏ k ∈ Finset.univ.erase j, V (x.1 k) (bitOfIdx n v k) :=
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    have heq2 : ∏ k ∈ Finset.univ.erase j, Vᴴ (bitOfIdx n u k) (Function.update x.1 j b₂ k) =
        ∏ k ∈ Finset.univ.erase j, Vᴴ (bitOfIdx n u k) (x.1 k) :=
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [heq1, heq2, Finset.prod_mul_distrib]; ring
  have hbit_upd : ∀ (x : {f : Fin n → Fin 2 // f j = 0}) (b : Fin 2) (k : Fin n),
      bitOfIdx n (idxOfBits n (Function.update x.1 j b)) k = Function.update x.1 j b k :=
    fun x b k => bitOfIdx_idxOfBits n _ k
  simp_rw [hbit_upd, hrow]
  rw [Finset.sum_comm]
  have hsum_v : ∑ v : Fin (2 ^ n), ∑ x : {f : Fin n → Fin 2 // f j = 0},
      ∑ u : Fin (2 ^ n),
        ρ.mat v u * (V b₁ (bitOfIdx n v j) * Vᴴ (bitOfIdx n u j) b₂) *
          ∏ k ∈ Finset.univ.erase j, V (x.1 k) (bitOfIdx n v k) * Vᴴ (bitOfIdx n u k) (x.1 k) =
      ∑ v : Fin (2 ^ n), ∑ u : Fin (2 ^ n),
        ρ.mat v u * (V b₁ (bitOfIdx n v j) * Vᴴ (bitOfIdx n u j) b₂) *
          if ∀ k : Fin n, k ≠ j → bitOfIdx n v k = bitOfIdx n u k then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    -- Equivalence `{f : Fin n → Fin 2 // f j = 0} ≃ (Finset.univ.erase j → Fin 2)`
    let eSub : {f : Fin n → Fin 2 // f j = 0} ≃ ({k : Fin n // k ≠ j} → Fin 2) :=
      { toFun := fun x k => x.1 k.1
        invFun := fun g => ⟨fun k => if h : k = j then 0 else g ⟨k, h⟩, by simp⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext; funext k; by_cases hk : k = j
          · subst hk; simp [hf]
          · simp [hk]
        right_inv := fun g => by funext ⟨k, hk⟩; simp [hk] }
    rw [← Equiv.sum_comp eSub.symm]
    have hprod_sub : ∀ g : {k : Fin n // k ≠ j} → Fin 2,
        ∏ k ∈ Finset.univ.erase j, V ((eSub.symm g).1 k) (bitOfIdx n v k) *
          Vᴴ (bitOfIdx n u k) ((eSub.symm g).1 k) =
        ∏ k : {k : Fin n // k ≠ j}, V (g k) (bitOfIdx n v k.1) * Vᴴ (bitOfIdx n u k.1) (g k) := by
      intro g
      rw [← Finset.prod_coe_sort (Finset.univ.erase j)]
      refine Finset.prod_bij (fun k _ => ⟨k.1, (Finset.mem_erase.mp k.2).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Subtype.ext (congrArg (fun x : {k : Fin n // k ≠ j} => x.1) h))
        (fun k _ => ⟨⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ => by simp [eSub, (Finset.mem_erase.mp k.2).1])
    simp_rw [hprod_sub]
    rw [← Fintype.prod_sum (fun (k : {k : Fin n // k ≠ j}) (c : Fin 2) =>
      V c (bitOfIdx n v k.1) * Vᴴ (bitOfIdx n u k.1) c)]
    have hsite : ∀ k : {k : Fin n // k ≠ j},
        ∑ c : Fin 2, V c (bitOfIdx n v k.1) * Vᴴ (bitOfIdx n u k.1) c =
        if bitOfIdx n v k.1 = bitOfIdx n u k.1 then 1 else 0 := by
      intro k
      have hU := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M (bitOfIdx n u k.1) (bitOfIdx n v k.1)) hVl
      simp only [Matrix.mul_apply, Matrix.one_apply] at hU
      have hcomm : ∑ c : Fin 2, V c (bitOfIdx n v k.1) * Vᴴ (bitOfIdx n u k.1) c =
          ∑ c : Fin 2, Vᴴ (bitOfIdx n u k.1) c * V c (bitOfIdx n v k.1) :=
        Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [hcomm, hU]
      by_cases h : bitOfIdx n v k.1 = bitOfIdx n u k.1 <;> simp [h, eq_comm]
    simp_rw [hsite]
    by_cases hall : ∀ k : Fin n, k ≠ j → bitOfIdx n v k = bitOfIdx n u k
    · rw [if_pos hall]
      exact Finset.prod_eq_one fun k _ => if_pos (hall k.1 k.2)
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨k, hk, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨k, hk⟩) (if_neg hne)
  rw [hsum_v]
  -- Re-index `(v, u)` with `v = u` off site `j` via `(c₂, c₁, x)`
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hrhs : ∑ c₂ : Fin 2, ∑ c₁ : Fin 2,
      ∑ x : {f : Fin n → Fin 2 // f j = 0},
        V b₁ c₁ * ρ.mat (idxOfBits n (Function.update x.1 j c₁)) (idxOfBits n (Function.update x.1 j c₂)) * Vᴴ c₂ b₂ =
      ∑ v : Fin (2 ^ n), ∑ u : Fin (2 ^ n),
        ρ.mat v u * (V b₁ (bitOfIdx n v j) * Vᴴ (bitOfIdx n u j) b₂) *
          if ∀ k : Fin n, k ≠ j → bitOfIdx n v k = bitOfIdx n u k then 1 else 0 := by
    let eTriple : (Fin 2 × Fin 2) × {f : Fin n → Fin 2 // f j = 0} ≃
        {p : Fin (2 ^ n) × Fin (2 ^ n) // ∀ k : Fin n, k ≠ j → bitOfIdx n p.1 k = bitOfIdx n p.2 k} :=
      { toFun := fun ⟨⟨c₂, c₁⟩, x⟩ =>
          ⟨(idxOfBits n (Function.update x.1 j c₁), idxOfBits n (Function.update x.1 j c₂)),
            fun k hk => by simp [bitOfIdx_idxOfBits, hk]⟩
        invFun := fun ⟨⟨v, u⟩, hvu⟩ =>
          ((bitOfIdx n u j, bitOfIdx n v j), ⟨Function.update (bitOfIdx n v) j 0, by simp⟩)
        left_inv := fun ⟨⟨c₂, c₁⟩, ⟨f, hf⟩⟩ => by
          refine Prod.ext (Prod.ext (by simp [bitOfIdx_idxOfBits]) (by simp [bitOfIdx_idxOfBits])) ?_
          apply Subtype.ext; funext k; by_cases hk : k = j
          · subst hk; simp [hf]
          · simp [bitOfIdx_idxOfBits, hk]
        right_inv := fun ⟨⟨v, u⟩, hvu⟩ => by
          apply Subtype.ext; apply Prod.ext
          · have : Function.update (Function.update (bitOfIdx n v) j 0) j (bitOfIdx n v j) = bitOfIdx n v := by
              funext k; by_cases hk : k = j <;> simp [hk]
            simp [this, idxOfBits_bitOfIdx]
          · have : Function.update (Function.update (bitOfIdx n v) j 0) j (bitOfIdx n u j) = bitOfIdx n u := by
              funext k; by_cases hk : k = j
              · subst hk; simp
              · simp [hk, hvu k hk]
            simp [this, idxOfBits_bitOfIdx] }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    calc ∑ t : (Fin 2 × Fin 2) × {f : Fin n → Fin 2 // f j = 0},
          V b₁ t.1.2 * ρ.mat (idxOfBits n (Function.update t.2.1 j t.1.2))
            (idxOfBits n (Function.update t.2.1 j t.1.1)) * Vᴴ t.1.1 b₂
        = ∑ p : {p : Fin (2 ^ n) × Fin (2 ^ n) // ∀ k : Fin n, k ≠ j → bitOfIdx n p.1 k = bitOfIdx n p.2 k},
            ρ.mat p.1.1 p.1.2 * (V b₁ (bitOfIdx n p.1.1 j) * Vᴴ (bitOfIdx n p.1.2 j) b₂) := by
          rw [← Equiv.sum_comp eTriple]
          refine Finset.sum_congr rfl fun ⟨⟨c₂, c₁⟩, x⟩ _ => ?_
          simp only [eTriple, Equiv.coe_fn_mk, bitOfIdx_idxOfBits, Function.update_self]; ring
      _ = ∑ p : Fin (2 ^ n) × Fin (2 ^ n),
            ρ.mat p.1 p.2 * (V b₁ (bitOfIdx n p.1 j) * Vᴴ (bitOfIdx n p.2 j) b₂) *
              if ∀ k : Fin n, k ≠ j → bitOfIdx n p.1 k = bitOfIdx n p.2 k then 1 else 0 := by
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [← Finset.sum_filter]
          refine (Finset.sum_subtype
            (Finset.univ.filter (fun p : Fin (2 ^ n) × Fin (2 ^ n) =>
              ∀ k : Fin n, k ≠ j → bitOfIdx n p.1 k = bitOfIdx n p.2 k))
            (fun p => by simp)
            (fun p => ρ.mat p.1 p.2 * (V b₁ (bitOfIdx n p.1 j) * Vᴴ (bitOfIdx n p.2 j) b₂))).symm
      _ = _ := Fintype.sum_prod_type _
  rw [← hrhs]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_mul]

/-- **Theorem 2 (`thm:dephasing`, Part 1 — Unconditional Stability)**:
For any unitarily equivalent non-unitary qubit dephasing channel `N = U ∘ D_p ∘ V` with
`p ∈ (0, 1/2]` and unitaries `U, V ∈ U(2)`, every `n ≥ 1`, and every finite `n`-qubit ensemble
`E = {P(x), ρ(x)}` with single-site marginals `ρ_{x,j}`:
  `n * χ(N) - χ(N^{⊗ n}; E) ≥ (8 * p * (1 - p) / ln 2) * ∑ x, P(x) * max_j det(ρ_{x,j})`. -/
theorem theorem2_dephasing_stability
    (N : QuantumChannel 2 2) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hN : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      N.applyMat X = U * (dephasingChannel p (le_of_lt hp0) (by linarith)).applyMat (V * X * Vᴴ) * Uᴴ)
    {n m : ℕ} (hn : 1 ≤ n) (P : ProbDist (Fin m)) (ρ : Fin m → DensityMatrix (2 ^ n)) :
    (8 * p * (1 - p) / Real.log 2) *
        ∑ x : Fin m, P.pmf x *
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
            (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) ≤
      (n : ℝ) * holevoCap N - holevoEnsembleN N n P ρ := by
  let Dp := dephasingChannel p (le_of_lt hp0) (by linarith)
  let N' : QuantumChannel 2 2 :=
    { numKraus := Dp.numKraus
      kraus := fun a => U * Dp.kraus a * V
      tracePreserving := by
        have h1 : ∀ a : Fin Dp.numKraus,
            (U * Dp.kraus a * V)ᴴ * (U * Dp.kraus a * V) = Vᴴ * ((Dp.kraus a)ᴴ * Dp.kraus a) * V := by
          intro a
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul]
        simp_rw [h1]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, Dp.tracePreserving, Matrix.mul_one, hVl] }
  have hN_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, N.applyMat X = N'.applyMat X := by
    intro X
    rw [hN X]
    unfold QuantumChannel.applyMat N'
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]; rfl
  -- `holevoCap N = 1`
  have hcap : holevoCap N = 1 := by
    have hconj_ent : ∀ (σ : DensityMatrix 2),
        matEntropy (N.applyMat σ.mat) = matEntropy (Dp.applyMat (V * σ.mat * Vᴴ)) := fun σ => by
      rw [hN σ.mat]; exact matEntropy_unitary_conj U hUl _
    have hbij : { r : ℝ | ∃ (k : ℕ) (Q : ProbDist (Fin k)) (σ : Fin k → DensityMatrix 2),
        r = holevoEnsemble N Q σ } =
        { r : ℝ | ∃ (k : ℕ) (Q : ProbDist (Fin k)) (σ : Fin k → DensityMatrix 2),
        r = holevoEnsemble Dp Q σ } := by
      ext r; constructor
      · rintro ⟨k, Q, σ, rfl⟩
        let σ' : Fin k → DensityMatrix 2 := fun x =>
          { mat := V * (σ x).mat * Vᴴ
            posSemidef := (σ x).posSemidef.mul_mul_conjTranspose_same V
            trace_one := by rw [Matrix.trace_mul_cycle, hVl, Matrix.one_mul, (σ x).trace_one] }
        refine ⟨k, Q, σ', ?_⟩
        unfold holevoEnsemble; dsimp only
        have havg : ∑ x : Fin k, (Q.pmf x : ℂ) • N.applyMat (σ x).mat =
            U * (∑ x : Fin k, (Q.pmf x : ℂ) • Dp.applyMat (σ' x).mat) * Uᴴ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          exact Finset.sum_congr rfl fun x _ => by rw [hN (σ x).mat]
        rw [havg, matEntropy_unitary_conj U hUl]
        congr 1; exact Finset.sum_congr rfl fun x _ => by rw [hconj_ent (σ x)]
      · rintro ⟨k, Q, σ, rfl⟩
        let σ' : Fin k → DensityMatrix 2 := fun x =>
          { mat := Vᴴ * (σ x).mat * V
            posSemidef := (σ x).posSemidef.conjTranspose_mul_mul_same V
            trace_one := by rw [Matrix.trace_mul_cycle, hVr, Matrix.one_mul, (σ x).trace_one] }
        refine ⟨k, Q, σ', ?_⟩
        unfold holevoEnsemble; dsimp only
        have hVback : ∀ x : Fin k, V * (σ' x).mat * Vᴴ = (σ x).mat := fun x => by
          change V * (Vᴴ * (σ x).mat * V) * Vᴴ = (σ x).mat
          calc V * (Vᴴ * (σ x).mat * V) * Vᴴ = (V * Vᴴ) * (σ x).mat * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
            _ = (σ x).mat := by rw [hVr, Matrix.one_mul, Matrix.mul_one]
        have havg : ∑ x : Fin k, (Q.pmf x : ℂ) • N.applyMat (σ' x).mat =
            U * (∑ x : Fin k, (Q.pmf x : ℂ) • Dp.applyMat (σ x).mat) * Uᴴ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          exact Finset.sum_congr rfl fun x _ => by rw [hN (σ' x).mat, hVback x]
        rw [havg, matEntropy_unitary_conj U hUl]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hconj_ent (σ' x), hVback x]
    unfold holevoCap
    rw [hbij]
    exact dephasingChannel_holevoCap p (le_of_lt hp0) (by linarith)
  -- Relate `channelPowerApply N n` to `U^{⊗ n} D_p^{⊗ n}(V^{⊗ n} · (V^{⊗ n})†) (U^{⊗ n})†`
  let Un := kronPowerMat n (fun _ => U)
  let Vn := kronPowerMat n (fun _ => V)
  have hUn_l : Unᴴ * Un = 1 := kronPowerMat_unitary U hUl
  have hVn_l : Vnᴴ * Vn = 1 := kronPowerMat_unitary V hVl
  have hpow_conj : ∀ X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      channelPowerApply N n X = Un * channelPowerApply Dp n (Vn * X * Vnᴴ) * Unᴴ := by
    intro X
    rw [channelPowerApply_eq_of_applyMat_eq N N' hN_eq X]
    unfold channelPowerApply N'
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hK : kronPowerMat n (fun i => U * Dp.kraus (s i) * V) =
        Un * kronPowerMat n (fun i => Dp.kraus (s i)) * Vn := by
      simp only [Un, Vn, kronPowerMat_mul]
    rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  let ρV : Fin m → DensityMatrix (2 ^ n) := fun x =>
    { mat := Vn * (ρ x).mat * Vnᴴ
      posSemidef := (ρ x).posSemidef.mul_mul_conjTranspose_same Vn
      trace_one := by rw [Matrix.trace_mul_cycle, hVn_l, Matrix.one_mul, (ρ x).trace_one] }
  have hchi_eq : holevoEnsembleN N n P ρ = holevoEnsembleN Dp n P ρV := by
    unfold holevoEnsembleN; dsimp only
    have havg : ∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply N n (ρ x).mat =
        Un * (∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply Dp n (ρV x).mat) * Unᴴ := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hpow_conj (ρ x).mat]
    rw [havg, matEntropy_unitary_conj Un hUn_l]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hpow_conj (ρ x).mat, matEntropy_unitary_conj Un hUn_l]
  have hdet_eq : ∀ (x : Fin m) (j : Fin n),
      (singleSiteMarginal (ρV x) j).mat.det.re = (singleSiteMarginal (ρ x) j).mat.det.re := by
    intro x j
    rw [singleSiteMarginal_conj_kronPower V hVl hVr (ρ x) j, Matrix.det_mul, Matrix.det_mul]
    have hdetV : V.det * Vᴴ.det = 1 := by
      rw [← Matrix.det_mul, hVr, Matrix.det_one]
    have : V.det * (singleSiteMarginal (ρ x) j).mat.det * Vᴴ.det = (singleSiteMarginal (ρ x) j).mat.det := by
      calc V.det * (singleSiteMarginal (ρ x) j).mat.det * Vᴴ.det
          = (V.det * Vᴴ.det) * (singleSiteMarginal (ρ x) j).mat.det := by ring
        _ = (singleSiteMarginal (ρ x) j).mat.det := by rw [hdetV, one_mul]
    rw [this]
  -- Upper bound `S(D_p^{⊗ n}(ρ̄_V)) ≤ n` and apply `dephasing_pointwise_bound`
  have havg_pos : (∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply Dp n (ρV x).mat).PosSemidef :=
    posSemidef_finset_sum _ fun x _ =>
      (channelPowerApply_posSemidef Dp (ρV x).posSemidef).smul (Complex.zero_le_real.mpr (P.nonneg x))
  have havg_tr : (∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply Dp n (ρV x).mat).trace = 1 := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, channelPowerApply_trace, smul_eq_mul, (ρV _).trace_one, mul_one,
      ← Complex.ofReal_sum, P.sum_one, Complex.ofReal_one]
  have hSavg_le : matEntropy (∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply Dp n (ρV x).mat) ≤ (n : ℝ) := by
    have h := matEntropy_le_log2_of_posSemidef_trace_one havg_pos havg_tr (by positivity)
    have hlog : log2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
      unfold log2
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
    linarith
  have hpt : ∀ x : Fin m,
      (8 * p * (1 - p) / Real.log 2) *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) ≤
      matEntropy (channelPowerApply Dp n (ρV x).mat) := by
    intro x
    rcases Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) with ⟨j, _, hj⟩
    rw [hj, ← hdet_eq x j]
    exact dephasing_pointwise_bound p hp0 hp1 (ρV x) j
  rw [hcap, mul_one, hchi_eq]
  unfold holevoEnsembleN
  have hsum_le : (8 * p * (1 - p) / Real.log 2) *
      ∑ x : Fin m, P.pmf x *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) ≤
      ∑ x : Fin m, P.pmf x * matEntropy (channelPowerApply Dp n (ρV x).mat) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc (8 * p * (1 - p) / Real.log 2) * (P.pmf x * _)
        = P.pmf x * ((8 * p * (1 - p) / Real.log 2) * _) := by ring
      _ ≤ P.pmf x * matEntropy (channelPowerApply Dp n (ρV x).mat) :=
          mul_le_mul_of_nonneg_left (hpt x) (P.nonneg x)
  linarith

/-- **Theorem 2 (`thm:dephasing`, Part 2 — Exact Equality Characterization)**:
For any unitarily equivalent non-unitary qubit dephasing channel `N = U ∘ D_p ∘ V` with
`p ∈ (0, 1/2]` and unitaries `U, V ∈ U(2)`, and any finite `n`-qubit ensemble `E = {P(x), ρ(x)}`:
`χ(N^{⊗ n}; E) = n * χ(N)` holds if and only if
1. the average output is maximally mixed `∑_x P(x) N^{⊗ n}(ρ_x) = (2^n)⁻¹ • I_{2^n}`, and
2. every signal `ρ_x` with `P(x) > 0` is a rotated computational-basis product state
   `(V^*)^{\otimes n} |a⟩⟨a| V^{\otimes n}` for some `a : Fin (2 ^ n)`. -/
theorem theorem2_dephasing_equality_iff
    (N : QuantumChannel 2 2) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hN : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      N.applyMat X = U * (dephasingChannel p (le_of_lt hp0) (by linarith)).applyMat (V * X * Vᴴ) * Uᴴ)
    {n m : ℕ} (P : ProbDist (Fin m)) (ρ : Fin m → DensityMatrix (2 ^ n)) :
    holevoEnsembleN N n P ρ = (n : ℝ) * holevoCap N ↔
      (∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply N n (ρ x).mat =
        ((((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ∧
      (∀ x : Fin m, 0 < P.pmf x → ∃ a : Fin (2 ^ n),
        (ρ x).mat = (kronPowerMat n (fun _ => V))ᴴ * Matrix.single a a (1 : ℂ) * kronPowerMat n (fun _ => V)) := by
  let Dp := dephasingChannel p (le_of_lt hp0) (by linarith)
  let N' : QuantumChannel 2 2 :=
    { numKraus := Dp.numKraus
      kraus := fun a => U * Dp.kraus a * V
      tracePreserving := by
        have h1 : ∀ a : Fin Dp.numKraus,
            (U * Dp.kraus a * V)ᴴ * (U * Dp.kraus a * V) = Vᴴ * ((Dp.kraus a)ᴴ * Dp.kraus a) * V := by
          intro a
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul]
        simp_rw [h1]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, Dp.tracePreserving, Matrix.mul_one, hVl] }
  have hN_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, N.applyMat X = N'.applyMat X := fun X => by
    rw [hN X]; unfold QuantumChannel.applyMat N'
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]; rfl
  have hcap : holevoCap N = 1 := by
    have hconj_ent : ∀ (σ : DensityMatrix 2),
        matEntropy (N.applyMat σ.mat) = matEntropy (Dp.applyMat (V * σ.mat * Vᴴ)) := fun σ => by
      rw [hN σ.mat]; exact matEntropy_unitary_conj U hUl _
    have hbij : { r : ℝ | ∃ (k : ℕ) (Q : ProbDist (Fin k)) (σ : Fin k → DensityMatrix 2),
        r = holevoEnsemble N Q σ } =
        { r : ℝ | ∃ (k : ℕ) (Q : ProbDist (Fin k)) (σ : Fin k → DensityMatrix 2),
        r = holevoEnsemble Dp Q σ } := by
      ext r; constructor
      · rintro ⟨k, Q, σ, rfl⟩
        let σ' : Fin k → DensityMatrix 2 := fun x =>
          { mat := V * (σ x).mat * Vᴴ
            posSemidef := (σ x).posSemidef.mul_mul_conjTranspose_same V
            trace_one := by rw [Matrix.trace_mul_cycle, hVl, Matrix.one_mul, (σ x).trace_one] }
        refine ⟨k, Q, σ', ?_⟩
        unfold holevoEnsemble; dsimp only
        have havg : ∑ x : Fin k, (Q.pmf x : ℂ) • N.applyMat (σ x).mat =
            U * (∑ x : Fin k, (Q.pmf x : ℂ) • Dp.applyMat (σ' x).mat) * Uᴴ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          exact Finset.sum_congr rfl fun x _ => by rw [hN (σ x).mat]
        rw [havg, matEntropy_unitary_conj U hUl]
        congr 1; exact Finset.sum_congr rfl fun x _ => by rw [hconj_ent (σ x)]
      · rintro ⟨k, Q, σ, rfl⟩
        let σ' : Fin k → DensityMatrix 2 := fun x =>
          { mat := Vᴴ * (σ x).mat * V
            posSemidef := (σ x).posSemidef.conjTranspose_mul_mul_same V
            trace_one := by rw [Matrix.trace_mul_cycle, hVr, Matrix.one_mul, (σ x).trace_one] }
        refine ⟨k, Q, σ', ?_⟩
        unfold holevoEnsemble; dsimp only
        have hVback : ∀ x : Fin k, V * (σ' x).mat * Vᴴ = (σ x).mat := fun x => by
          change V * (Vᴴ * (σ x).mat * V) * Vᴴ = (σ x).mat
          calc V * (Vᴴ * (σ x).mat * V) * Vᴴ = (V * Vᴴ) * (σ x).mat * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
            _ = (σ x).mat := by rw [hVr, Matrix.one_mul, Matrix.mul_one]
        have havg : ∑ x : Fin k, (Q.pmf x : ℂ) • N.applyMat (σ' x).mat =
            U * (∑ x : Fin k, (Q.pmf x : ℂ) • Dp.applyMat (σ x).mat) * Uᴴ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          exact Finset.sum_congr rfl fun x _ => by rw [hN (σ' x).mat, hVback x]
        rw [havg, matEntropy_unitary_conj U hUl]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hconj_ent (σ' x), hVback x]
    unfold holevoCap; rw [hbij]; exact dephasingChannel_holevoCap p (le_of_lt hp0) (by linarith)
  let Un := kronPowerMat n (fun _ => U)
  let Vn := kronPowerMat n (fun _ => V)
  have hUn_l : Unᴴ * Un = 1 := kronPowerMat_unitary U hUl
  have hUn_r : Un * Unᴴ = 1 := kronPowerMat_unitary_right U hUr
  have hVn_l : Vnᴴ * Vn = 1 := kronPowerMat_unitary V hVl
  have hVn_r : Vn * Vnᴴ = 1 := kronPowerMat_unitary_right V hVr
  have hpow_conj : ∀ X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      channelPowerApply N n X = Un * channelPowerApply Dp n (Vn * X * Vnᴴ) * Unᴴ := by
    intro X
    rw [channelPowerApply_eq_of_applyMat_eq N N' hN_eq X]
    unfold channelPowerApply N'
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hK : kronPowerMat n (fun i => U * Dp.kraus (s i) * V) =
        Un * kronPowerMat n (fun i => Dp.kraus (s i)) * Vn := by
      simp only [Un, Vn, kronPowerMat_mul]
    rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  let ρV : Fin m → DensityMatrix (2 ^ n) := fun x =>
    { mat := Vn * (ρ x).mat * Vnᴴ
      posSemidef := (ρ x).posSemidef.mul_mul_conjTranspose_same Vn
      trace_one := by rw [Matrix.trace_mul_cycle, hVn_l, Matrix.one_mul, (ρ x).trace_one] }
  let avgD : DensityMatrix (2 ^ n) :=
    { mat := ∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply N n (ρ x).mat
      posSemidef := posSemidef_finset_sum _ fun x _ =>
        (channelPowerApply_posSemidef N (ρ x).posSemidef).smul (Complex.zero_le_real.mpr (P.nonneg x))
      trace_one := by
        rw [Matrix.trace_sum]
        simp_rw [Matrix.trace_smul, channelPowerApply_trace, smul_eq_mul, (ρ _).trace_one, mul_one,
          ← Complex.ofReal_sum, P.sum_one, Complex.ofReal_one] }
  have hlog : log2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
    unfold log2
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
  have hSavg_le : matEntropy avgD.mat ≤ (n : ℝ) := by
    have h := matEntropy_le_log2_of_posSemidef_trace_one avgD.posSemidef avgD.trace_one (by positivity)
    linarith
  have hS_nn : ∀ x : Fin m, 0 ≤ matEntropy (channelPowerApply N n (ρ x).mat) := fun x =>
    matEntropy_nonneg_of_posSemidef_trace_one (channelPowerApply_posSemidef N (ρ x).posSemidef)
      (by rw [channelPowerApply_trace, (ρ x).trace_one])
  have hsum_nn : 0 ≤ ∑ x : Fin m, P.pmf x * matEntropy (channelPowerApply N n (ρ x).mat) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hS_nn x)
  rw [hcap, mul_one]
  unfold holevoEnsembleN
  constructor
  · intro heq
    have hSavg_eq : matEntropy avgD.mat = log2 ((2 ^ n : ℕ) : ℝ) := by
      change matEntropy avgD.mat - _ = _ at heq
      linarith
    have hsum0 : ∑ x : Fin m, P.pmf x * matEntropy (channelPowerApply N n (ρ x).mat) = 0 := by
      change matEntropy avgD.mat - _ = _ at heq
      linarith
    refine ⟨(matEntropy_eq_log2_iff (by positivity) avgD).mp hSavg_eq, fun x hpx => ?_⟩
    have hterm0 : P.pmf x * matEntropy (channelPowerApply N n (ρ x).mat) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (P.nonneg y) (hS_nn y)).mp hsum0 x (Finset.mem_univ x)
    have hSx0 : matEntropy (channelPowerApply N n (ρ x).mat) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hpx)
    rw [hpow_conj (ρ x).mat, matEntropy_unitary_conj Un hUn_l] at hSx0
    obtain ⟨a, ha⟩ := (dephasing_entropy_eq_zero_iff p hp0 hp1 (ρV x)).mp hSx0
    change Vn * (ρ x).mat * Vnᴴ = Matrix.single a a (1 : ℂ) at ha
    refine ⟨a, ?_⟩
    calc (ρ x).mat = (Vnᴴ * Vn) * (ρ x).mat * (Vnᴴ * Vn) := by rw [hVn_l, Matrix.one_mul, Matrix.mul_one]
      _ = Vnᴴ * (Vn * (ρ x).mat * Vnᴴ) * Vn := by simp only [Matrix.mul_assoc]
      _ = Vnᴴ * Matrix.single a a (1 : ℂ) * Vn := by rw [ha]
  · rintro ⟨havg, hsig⟩
    have hSavg_eq : matEntropy avgD.mat = (n : ℝ) := by
      rw [← hlog]
      exact (matEntropy_eq_log2_iff (by positivity) avgD).mpr havg
    have hsum0 : ∑ x : Fin m, P.pmf x * matEntropy (channelPowerApply N n (ρ x).mat) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hpx : P.pmf x = 0
      · rw [hpx, zero_mul]
      · obtain ⟨a, ha⟩ := hsig x (lt_of_le_of_ne (P.nonneg x) (Ne.symm hpx))
        have hρV : (ρV x).mat = Matrix.single a a (1 : ℂ) := by
          change Vn * (ρ x).mat * Vnᴴ = _
          rw [ha]
          calc Vn * (Vnᴴ * Matrix.single a a 1 * Vn) * Vnᴴ
              = (Vn * Vnᴴ) * Matrix.single a a 1 * (Vn * Vnᴴ) := by simp only [Matrix.mul_assoc]
            _ = Matrix.single a a 1 := by rw [hVn_r, Matrix.one_mul, Matrix.mul_one]
        have hS0 := (dephasing_entropy_eq_zero_iff p hp0 hp1 (ρV x)).mpr ⟨a, hρV⟩
        rw [hpow_conj (ρ x).mat, matEntropy_unitary_conj Un hUn_l, hS0, mul_zero]
    change matEntropy avgD.mat - _ = _
    rw [hSavg_eq, hsum0, sub_zero]

end

end InfoTheory.PaperProofs.QubitHolevoStability
