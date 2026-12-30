import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPSize
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPParameters
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPCoefficientBounds

/-! # Theorem 4 with explicit rational rows and encoding bounds -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory

theorem bernsteinSimplexPoint_injective {k l N : ℕ} (hN : 0 < N) :
    Function.Injective (fun m : BernsteinSimplexNumerators k l N =>
      fun i => (bernsteinSimplexPoint m i : ℝ)) := by
  intro m m' he
  apply Subtype.ext
  funext i
  apply Fin.ext
  have h := congrFun he i
  simp only [bernsteinSimplexPoint, Rat.cast_div, Rat.cast_natCast] at h
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  exact_mod_cast (div_left_inj₀ hN').mp h

theorem bernsteinDirectionPoint_injective {b J : ℕ} (hJ : 0 < J) :
    Function.Injective (fun m : BernsteinDirectionNumerators b J =>
      fun i => (bernsteinDirectionPoint m i : ℝ)) := by
  intro m m' he
  apply Subtype.ext
  funext i
  apply Fin.ext
  have h := congrFun he i
  simp only [bernsteinDirectionPoint, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast] at h
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  exact_mod_cast (sub_left_inj.mp ((div_left_inj₀ hJ').mp h))

private theorem bernsteinSimplexNumerators_card {k l N : ℕ} (hN : 0 < N) :
    Fintype.card (BernsteinSimplexNumerators k l N) = (simplexGrid k l N).card := by
  classical
  let f : BernsteinSimplexNumerators k l N → ↥(simplexGrid k l N) :=
    fun m => ⟨_, bernsteinSimplexPoint_mem hN m⟩
  have hf : Function.Bijective f := by
    constructor
    · intro m m' h
      exact bernsteinSimplexPoint_injective hN (congrArg Subtype.val h)
    · intro z
      obtain ⟨m, hm⟩ := exists_bernsteinSimplexPoint hN z.prop
      exact ⟨m, Subtype.ext hm⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f hf)

private theorem bernsteinDirectionNumerators_card {b J : ℕ} (hJ : 0 < J) :
    Fintype.card (BernsteinDirectionNumerators b J) = (dirGrid b J).card := by
  classical
  let f : BernsteinDirectionNumerators b J → ↥(dirGrid b J) :=
    fun m => ⟨_, bernsteinDirectionPoint_mem m⟩
  have hf : Function.Bijective f := by
    constructor
    · intro m m' h
      exact bernsteinDirectionPoint_injective hJ (congrArg Subtype.val h)
    · intro v
      obtain ⟨m, hm⟩ := exists_bernsteinDirectionPoint v.prop
      exact ⟨m, Subtype.ext hm⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f hf)

theorem bernsteinLPRow_card {k l : ℕ} {A0 M0 ε : ℝ} (p : BernsteinLPParams k l A0 M0 ε) :
    Fintype.card (BernsteinLPRow k l p.n p.N p.J) = bernsteinLPNumRows p := by
  simp only [BernsteinLPRow, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_unit, bernsteinLPNumRows, bernsteinLPNumVars,
    bernsteinSimplexNumerators_card p.hN1, bernsteinDirectionNumerators_card p.hJ1]
  rw [add_assoc]

/-- The rational upper bound (M_0=lceillog_2(kell)
ceil) can be computed with
the integer ceiling logarithm. -/
theorem bernsteinM0_eq {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Nat.clog 2 (k * l) = Nat.ceil (log2 ((k : ℝ) * (l : ℝ))) := by
  have hlog (m : ℕ) : log2 ((k : ℝ) * (l : ℝ)) ≤ (m : ℝ) ↔ k * l ≤ 2 ^ m := by
    unfold log2
    rw [div_le_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
    rw [Real.log_le_log_iff (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  refine le_antisymm ?_ ?_
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr ((hlog _).mp (Nat.le_ceil _))
  · exact Nat.ceil_le.mpr ((hlog _).mpr (Nat.le_pow_clog (by decide) _))

/-- The rational slope used for mesh selection rounds up only the logarithmic term. -/
def rationalBernsteinSlope (k l : ℕ) (Dmax₁ Dmax₂ : ℚ) (lam : ℚ × ℚ) : ℚ :=
  (Nat.clog 2 (k * l) : ℚ) + lam.1 * Dmax₁ + lam.2 * Dmax₂

theorem rationalBernsteinSlope_bounds {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (Dmax₁ Dmax₂ : ℚ) (lam : ℚ × ℚ) :
    let A := A0Const (Fin k) (Fin l) (Dmax₁ : ℝ) (Dmax₂ : ℝ) ((lam.1 : ℝ), (lam.2 : ℝ))
    let A' := (rationalBernsteinSlope k l Dmax₁ Dmax₂ lam : ℝ)
    A ≤ A' ∧ A' ≤ A + 1 := by
  have hp : (1 : ℝ) ≤ (k : ℝ) * (l : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hk hl)
  have hlog : 0 ≤ log2 ((k : ℝ) * (l : ℝ)) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg hp) (Real.log_nonneg (by norm_num))
  simp only [A0Const, Fintype.card_fin, rationalBernsteinSlope,
    Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, bernsteinM0_eq hk hl]
  exact ⟨by linarith only [Nat.le_ceil (log2 ((k : ℝ) * (l : ℝ)))],
    by linarith only [Nat.ceil_lt_add_one hlog]⟩

noncomputable def bernsteinRealEnclosure {k l N : ℕ}
    (Fbar : BernsteinSimplexNumerators k l N → ℚ)
    (z : Fin ((k - 1) + (l - 1)) → ℝ) : ℝ := by
  classical
  exact if h : ∃ m : BernsteinSimplexNumerators k l N,
      (fun i => (bernsteinSimplexPoint m i : ℝ)) = z then (Fbar h.choose : ℝ) else 0

theorem bernsteinRealEnclosure_at_grid {k l N : ℕ} (hN : 0 < N)
    (Fbar : BernsteinSimplexNumerators k l N → ℚ) (m : BernsteinSimplexNumerators k l N) :
    bernsteinRealEnclosure Fbar (fun i => (bernsteinSimplexPoint m i : ℝ)) = (Fbar m : ℝ) := by
  classical
  have h : ∃ m' : BernsteinSimplexNumerators k l N,
      (fun i => (bernsteinSimplexPoint m' i : ℝ)) = (fun i => (bernsteinSimplexPoint m i : ℝ)) :=
    ⟨m, rfl⟩
  unfold bernsteinRealEnclosure
  rw [dite_eq_left h, bernsteinSimplexPoint_injective hN h.choose_spec]

/-- The encoded matrix has a feasible point and precisely the analytic LP's optimum.
Its structural dimensions and coefficient widths are explicit, so the cited LP runtime bound
is applied to a budget for the actual rows and coefficients. -/
theorem theorem4_rational_bernstein_lp {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1))
    (P : ProbDist (Fin k × Fin l)) (d₁ : Fin k → Fin k → ℝ) (d₂ : Fin l → Fin l → ℝ)
    {Dmax₁ Dmax₂ : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax₁)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax₂)
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    {M0 ε : ℚ} (hM0 : log2 ((k : ℝ) * (l : ℝ)) ≤ (M0 : ℝ))
    (p : BernsteinLPParams k l (A0Const (Fin k) (Fin l) Dmax₁ Dmax₂ lam) (M0 : ℝ) (ε : ℝ))
    (Fbar : BernsteinSimplexNumerators k l p.N → ℚ)
    (hFbar : ∀ m : BernsteinSimplexNumerators k l p.N,
      letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
      let z := fun i => (bernsteinSimplexPoint m i : ℝ)
      let hz := simplexGrid_subset (bernsteinSimplexPoint_mem p.hN1 m)
      let a := probDistOfAffine hk (splitA z) hz.1
      let b := probDistOfAffine hl (splitB z) hz.2
      terminalReward P d₁ d₂ lam a b ≤ (Fbar m : ℝ) ∧
        (Fbar m : ℝ) ≤ terminalReward P d₁ d₂ lam a b + (ε : ℝ) / 16)
    (khachiyan : KhachiyanLPInput) {inputBits : ℕ}
    (hM : BernsteinRatHeight M0 inputBits) (hε : BernsteinRatHeight ε inputBits)
    (hF : ∀ m, BernsteinRatHeight (Fbar m) inputBits) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    let d := (k - 1) + (l - 1)
    let Q := mkRationalBernsteinLP k l p.n p.N p.J p.hn2 M0 ε Fbar
    let G0 := sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform
    let W := 4 * bernsteinLPCoefficientHeight k l p.n p.N p.J inputBits + 7
    (∃ c, Q.Feasible c) ∧
      G0 ≤ Q.value ∧ Q.value ≤ G0 + (5 / 8 : ℝ) * (ε : ℝ) ∧ Q.value < G0 + (ε : ℝ) ∧
      Fintype.card (BernsteinLPColumn d p.n) = (p.n + 1) ^ d ∧
      Fintype.card (BernsteinLPRow k l p.n p.N p.J) ≤
        2 * (p.n + 1) ^ d + (p.N + 1) ^ d * (1 + 2 * d * (2 * p.J + 1) ^ (d - 1)) ∧
      (∀ r j, bernsteinRatBitLength (Q.coef r j) ≤ W) ∧
      (∀ r, bernsteinRatBitLength (Q.rhs r) ≤ W) ∧
      (∀ j, bernsteinRatBitLength (Q.objective j) ≤ W) ∧
      bernsteinLPCoefficientPayload Q ≤
        (Fintype.card (BernsteinLPColumn d p.n) + Fintype.card (BernsteinLPRow k l p.n p.N p.J) *
          (1 + Fintype.card (BernsteinLPColumn d p.n))) * W ∧
      khachiyan.lpSolveTime (Fintype.card (BernsteinLPColumn d p.n))
        (Fintype.card (BernsteinLPRow k l p.n p.N p.J)) W ≤
        khachiyan.C_lp * (Fintype.card (BernsteinLPColumn d p.n) +
          Fintype.card (BernsteinLPRow k l p.n p.N p.J) + W + 1) ^ khachiyan.deg_lp := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let F := bernsteinRealEnclosure Fbar
  have hFconvert (m) : (Fbar m : ℝ) = F (fun i => (bernsteinSimplexPoint m i : ℝ)) :=
    (bernsteinRealEnclosure_at_grid p.hN1 Fbar m).symm
  have hFreal (z) (hz : z ∈ simplexGrid k l p.N) :
      terminalReward P d₁ d₂ lam (probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1)
          (probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2) ≤ F z ∧
        F z ≤ terminalReward P d₁ d₂ lam (probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1)
          (probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2) + (ε : ℝ) / 16 := by
    obtain ⟨m, rfl⟩ := exists_bernsteinSimplexPoint p.hN1 hz
    simpa only [← hFconvert m] using hFbar m
  obtain ⟨⟨c, hc⟩, hlo, hup, hlt, _⟩ :=
    theorem4_explicit_bernstein_lp hk hl hd P d₁ d₂ hd₁ hd₂ hd₁_diag hd₂_diag hlam hM0 p F
      hFreal khachiyan 0
  obtain ⟨hcoef, hrhs, hobj⟩ := rationalBernsteinLP_coefficient_height p.hn2 hM hε Fbar hF
  dsimp only
  rw [rationalBernsteinLP_value_eq p Fbar F hFconvert]
  refine ⟨⟨c, (rationalBernsteinLP_feasible_iff p Fbar F hFconvert c).mpr hc⟩, hlo, hup, hlt,
    bernsteinLPNumVars_eq p, ?_, fun r j => (hcoef r j).bitLength_le,
    fun r => (hrhs r).bitLength_le, fun j => (hobj j).bitLength_le,
    bernsteinLPCoefficientPayload_le _ _ (fun j => (hobj j).bitLength_le)
      (fun r => (hrhs r).bitLength_le) (fun r j => (hcoef r j).bitLength_le),
    khachiyan.poly_bound _ _ _⟩
  rw [bernsteinLPRow_card]
  simpa only [bernsteinLPNumVars_eq] using bernsteinLPNumRows_le p


/-- For the manuscript's parameter selection, the column count, row count and per-coefficient
bit budget all have polynomial upper bounds. The natural ceiling used in the bit polynomial
adds at most one to the real mesh bound. -/
theorem theorem4_bernstein_lp_polynomial_size {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) (M0 : ℝ) (hM0 : 0 < M0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A0 ε : ℝ} (hA0 : 0 ≤ A0) (hε : 0 < ε) (hε₁ : ε ≤ 1)
      (inputBits : ℕ),
      let p := mkBernsteinLPParams hk hl hd hε hε₁ hM0 hA0
      let d := (k - 1) + (l - 1)
      let S := C * ((A0 + 8) / ε) ^ 43
      let B := k + l + 3 * Nat.ceil S + 2 + inputBits
      (Fintype.card (BernsteinLPColumn d p.n) : ℝ) ≤ S ^ d ∧
        (Fintype.card (BernsteinLPRow k l p.n p.N p.J) : ℝ) ≤
          2 * S ^ d + S ^ d * (1 + 2 * (d : ℝ) * S ^ (d - 1)) ∧
        bernsteinLPCoefficientHeight k l p.n p.N p.J inputBits ≤ bernsteinLPHeightPolynomial d B ∧
        (Nat.ceil S : ℝ) ≤ S + 1 := by
  obtain ⟨C, hC, hs⟩ := mkBernsteinLPParams_size_bound hk hl hd M0 hM0
  refine ⟨C, hC, ?_⟩
  intro A0 ε hA0 hε hε₁ inputBits
  obtain ⟨hn, hN, hJ, hv, hr⟩ := hs hA0 hε hε₁
  let p := mkBernsteinLPParams hk hl hd hε hε₁ hM0 hA0
  let S := C * ((A0 + 8) / ε) ^ 43
  have hceil : S ≤ (Nat.ceil S : ℝ) := Nat.le_ceil _
  have hn' : p.n ≤ Nat.ceil S := by
    exact_mod_cast (show (p.n : ℝ) ≤ (Nat.ceil S : ℝ) by linarith only [hn, hceil])
  have hN' : p.N ≤ Nat.ceil S := by
    exact_mod_cast (show (p.N : ℝ) ≤ (Nat.ceil S : ℝ) by linarith only [hN, hceil])
  have hJ' : 2 * p.J ≤ Nat.ceil S := by
    exact_mod_cast (show 2 * (p.J : ℝ) ≤ (Nat.ceil S : ℝ) by linarith only [hJ, hceil])
  dsimp only
  refine ⟨hv, ?_, ?_, (Nat.ceil_lt_add_one (by positivity : 0 ≤ S)).le⟩
  · rwa [bernsteinLPRow_card]
  · change bernsteinLPCoefficientHeight k l p.n p.N p.J inputBits ≤
      bernsteinLPHeightPolynomial ((k - 1) + (l - 1)) (k + l + 3 * Nat.ceil S + 2 + inputBits)
    exact bernsteinLPCoefficientHeight_le_polynomial (by omega)


/-- The executable mesh selection at a rational slope upper bound yields admissible
parameters at the original slope. A unit rounding allowance changes only the
constant shift inside the polynomial bound. -/
theorem theorem4_rational_bernstein_polynomial_size {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) (M0 : ℚ) (hM0 : 0 < (M0 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A0 : ℝ} {A0hat ε : ℚ} (hA0 : 0 ≤ A0)
        (hLower : A0 ≤ (A0hat : ℝ)) (hUpper : (A0hat : ℝ) ≤ A0 + 1)
        (hε : 0 < (ε : ℝ)) (hε₁ : (ε : ℝ) ≤ 1) (inputBits : ℕ),
      let r := rationalBernsteinMeshes k l A0hat M0 ε
      let d := (k - 1) + (l - 1)
      let S := C * ((A0 + 9) / (ε : ℝ)) ^ 43
      let B := k + l + 3 * Nat.ceil S + 2 + inputBits
      (∃ p : BernsteinLPParams k l A0 (M0 : ℝ) (ε : ℝ),
        (r.eta : ℝ) = p.η ∧ r.n = p.n ∧ r.N = p.N ∧ r.J = p.J) ∧
      (Fintype.card (BernsteinLPColumn d r.n) : ℝ) ≤ S ^ d ∧
      (Fintype.card (BernsteinLPRow k l r.n r.N r.J) : ℝ) ≤
        2 * S ^ d + S ^ d * (1 + 2 * (d : ℝ) * S ^ (d - 1)) ∧
      bernsteinLPCoefficientHeight k l r.n r.N r.J inputBits ≤ bernsteinLPHeightPolynomial d B ∧
      (Nat.ceil S : ℝ) ≤ S + 1 := by
  obtain ⟨C, hC, hs⟩ := mkBernsteinLPParams_size_bound hk hl hd (M0 : ℝ) hM0
  refine ⟨C, hC, ?_⟩
  intro A0 A0hat ε hA0 hLower hUpper hε hε₁ inputBits
  let r := rationalBernsteinMeshes k l A0hat M0 ε
  let d := (k - 1) + (l - 1)
  let S₀ := C * (((A0hat : ℝ) + 8) / (ε : ℝ)) ^ 43
  let S := C * ((A0 + 9) / (ε : ℝ)) ^ 43
  let B := k + l + 3 * Nat.ceil S + 2 + inputBits
  have hA0hat : 0 ≤ (A0hat : ℝ) := hA0.trans hLower
  let p' := mkBernsteinLPParams hk hl hd hε hε₁ hM0 hA0hat
  let p := p'.weakenSlope hA0 hLower
  obtain ⟨heta, hn, hN, hJ⟩ := rationalBernsteinMeshes_eq hk hl hd hA0hat hM0 hε hε₁
  obtain ⟨hnS, hNS, hJS, hvS, hrS⟩ := hs hA0hat hε hε₁
  have hS : S₀ ≤ S := by
    have hq : (((A0hat : ℝ) + 8) / (ε : ℝ)) ≤ (A0 + 9) / (ε : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hUpper]) hε.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _)
      (zero_le_one.trans hC)
  have hS₀ : 0 ≤ S₀ := by positivity
  have hceil : S ≤ (Nat.ceil S : ℝ) := Nat.le_ceil _
  have hnC : p'.n ≤ Nat.ceil S := by
    exact_mod_cast (show (p'.n : ℝ) ≤ (Nat.ceil S : ℝ) by linarith only [hnS, hS, hceil])
  have hNC : p'.N ≤ Nat.ceil S := by
    exact_mod_cast (show (p'.N : ℝ) ≤ (Nat.ceil S : ℝ) by linarith only [hNS, hS, hceil])
  have hJC : 2 * p'.J ≤ Nat.ceil S := by
    exact_mod_cast (show 2 * (p'.J : ℝ) ≤ (Nat.ceil S : ℝ) by linarith only [hJS, hS, hceil])
  change (∃ q : BernsteinLPParams k l A0 (M0 : ℝ) (ε : ℝ),
      (r.eta : ℝ) = q.η ∧ r.n = q.n ∧ r.N = q.N ∧ r.J = q.J) ∧
    (Fintype.card (BernsteinLPColumn d r.n) : ℝ) ≤ S ^ d ∧
    (Fintype.card (BernsteinLPRow k l r.n r.N r.J) : ℝ) ≤
      2 * S ^ d + S ^ d * (1 + 2 * (d : ℝ) * S ^ (d - 1)) ∧
    bernsteinLPCoefficientHeight k l r.n r.N r.J inputBits ≤ bernsteinLPHeightPolynomial d B ∧
    (Nat.ceil S : ℝ) ≤ S + 1
  refine ⟨⟨p, heta, hn, hN, hJ⟩, ?_, ?_, ?_, (Nat.ceil_lt_add_one (hS₀.trans hS)).le⟩
  · rw [hn]
    exact hvS.trans (pow_le_pow_left₀ hS₀ hS _)
  · rw [hn, hN, hJ, bernsteinLPRow_card p']
    refine hrS.trans ?_
    gcongr
  · rw [hn, hN, hJ]
    change bernsteinLPCoefficientHeight k l p'.n p'.N p'.J inputBits ≤
      bernsteinLPHeightPolynomial d (k + l + 3 * Nat.ceil S + 2 + inputBits)
    exact bernsteinLPCoefficientHeight_le_polynomial (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
