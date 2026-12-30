import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierWeights
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Binary Starting-State Discrepancy (Counterexample to State Insensitivity)

Formalizes Section III.B of *Oscillations in LZ78 Redundancy for Markov Sources*:
- Existence and uniqueness of `v ∈ (0, 1)` solving `(1 - v)(1 - v³) = v³`.
- Sharp bounds `v > (√5 - 1)/2 > 1/2` and `v³ < 1 - v < v²`.
- The strictly positive binary stochastic matrix `P = [[v, 1 - v], [1 - v³, v³]]` is lattice
  with span `d = -log v` and has strictly distinct modulo-`d` state phases `c₀ ≢ c₁ (mod d)`.
- Nonzero opposite mark weights `β_{0,0} = -β_{1,0} ≠ 0`.
- Strictly nonzero first Fourier harmonic difference `widehat{(T₀)₀}(1) - widehat{(T₁)₀}(1) ≠ 0`,
  refuting `O(1/m)` initial-state insensitivity of normalized expected tail counts.
- Nonvanishing phase-weighted mean sum `∑_i t_i exp(i ω (c_i + log t_i)) ≠ 0` for any
  probability row `t` with `t₀ ≥ v > 1/2`, showing the equilibrium proportion `q` oscillates.
-/

noncomputable section

open Finset Filter Topology Complex
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. The Algebraic Parameter `v ∈ (0, 1)` -/

/-- Auxiliary polynomial `f(x) = (1 - x)(1 - x³) - x³`. -/
def binaryPoly (x : ℝ) : ℝ := (1 - x) * (1 - x ^ 3) - x ^ 3

lemma strictAntiOn_binaryPoly : StrictAntiOn binaryPoly (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold binaryPoly
  have hx0 : 0 ≤ x := hx.1
  have hy1 : y ≤ 1 := hy.2
  have hpow : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx0 (by norm_num)
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have h1y : 0 ≤ 1 - y := by linarith [hy.2]
  have h1x3 : 0 ≤ 1 - x ^ 3 := by nlinarith [pow_le_one₀ hx0 hx.2 (n := 3)]
  have h1y3 : 0 ≤ 1 - y ^ 3 := by nlinarith [pow_le_one₀ hy.1 hy.2 (n := 3)]
  have hprod : (1 - y) * (1 - y ^ 3) ≤ (1 - x) * (1 - x ^ 3) :=
    mul_le_mul (by linarith) (by linarith) h1y3 h1x
  linarith

/-- Existence and uniqueness of `v ∈ (0, 1)` solving `(1 - v)(1 - v³) = v³`. -/
theorem existsUnique_binaryParam :
    ∃! v : ℝ, v ∈ Set.Ioo 0 1 ∧ (1 - v) * (1 - v ^ 3) = v ^ 3 := by
  have hcont : ContinuousOn binaryPoly (Set.Icc 0 1) := by
    unfold binaryPoly; fun_prop
  have h0 : binaryPoly 0 = 1 := by unfold binaryPoly; norm_num
  have h1 : binaryPoly 1 = -1 := by unfold binaryPoly; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (binaryPoly 1) (binaryPoly 0) := by rw [h0, h1]; norm_num
  obtain ⟨v, hvIcc, hv0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hv_pos : 0 < v := by
    rcases eq_or_lt_of_le hvIcc.1 with rfl | h
    · linarith
    · exact h
  have hv_lt : v < 1 := by
    rcases eq_or_lt_of_le hvIcc.2 with rfl | h
    · linarith
    · exact h
  refine ⟨v, ⟨⟨hv_pos, hv_lt⟩, sub_eq_zero.mp hv0⟩, ?_⟩
  intro w ⟨hwIoo, hweq⟩
  have hw0 : binaryPoly w = 0 := sub_eq_zero.mpr hweq
  have hwIcc : w ∈ Set.Icc 0 1 := ⟨le_of_lt hwIoo.1, le_of_lt hwIoo.2⟩
  rcases lt_trichotomy w v with hlt | rfl | hgt
  · linarith [strictAntiOn_binaryPoly hwIcc hvIcc hlt]
  · rfl
  · linarith [strictAntiOn_binaryPoly hvIcc hwIcc hgt]

/-- The unique root `v ∈ (0, 1)` of `(1 - v)(1 - v³) = v³`. -/
def binaryParam : ℝ := Classical.choose existsUnique_binaryParam

lemma binaryParam_mem : binaryParam ∈ Set.Ioo 0 1 :=
  (Classical.choose_spec existsUnique_binaryParam).1.1

lemma binaryParam_eq : (1 - binaryParam) * (1 - binaryParam ^ 3) = binaryParam ^ 3 :=
  (Classical.choose_spec existsUnique_binaryParam).1.2

lemma binaryParam_pos : 0 < binaryParam := binaryParam_mem.1
lemma binaryParam_lt_one : binaryParam < 1 := binaryParam_mem.2

/-- Golden-ratio lower bound `v > (√5 - 1)/2 > 1/2`. -/
lemma golden_lt_binaryParam : (Real.sqrt 5 - 1) / 2 < binaryParam := by
  let v0 : ℝ := (Real.sqrt 5 - 1) / 2
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hv0_pos : 0 < v0 := by dsimp [v0]; linarith
  have hv0_lt1 : v0 < 1 := by dsimp [v0]; linarith
  have hv0_sq : v0 ^ 2 = 1 - v0 := by
    dsimp [v0]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hv0_cube : (1 - v0) * (1 - v0 ^ 2) = v0 ^ 3 := by nlinarith
  have hv0_pow : v0 ^ 3 < v0 ^ 2 := by nlinarith
  have hf_v0 : 0 < binaryPoly v0 := by
    unfold binaryPoly
    have : (1 - v0) * (1 - v0 ^ 2) < (1 - v0) * (1 - v0 ^ 3) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  have hf_v : binaryPoly binaryParam = 0 := sub_eq_zero.mpr binaryParam_eq
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hf_v; linarith
  · have := strictAntiOn_binaryPoly ⟨le_of_lt binaryParam_pos, le_of_lt binaryParam_lt_one⟩
      ⟨le_of_lt hv0_pos, le_of_lt hv0_lt1⟩ hlt
    linarith

lemma half_lt_binaryParam : (1 / 2 : ℝ) < binaryParam := by
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith [golden_lt_binaryParam]

/-- Key separation `v³ < 1 - v < v²`. -/
lemma binaryParam_sep :
    binaryParam ^ 3 < 1 - binaryParam ∧ 1 - binaryParam < binaryParam ^ 2 := by
  have hv0 := binaryParam_pos
  have hv1 := binaryParam_lt_one
  constructor
  · have h1 : 1 - binaryParam ^ 3 < 1 := by nlinarith [pow_pos hv0 3]
    have h2 : 0 < 1 - binaryParam := by linarith
    nlinarith [binaryParam_eq]
  · let v0 : ℝ := (Real.sqrt 5 - 1) / 2
    have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hv0_pos : 0 < v0 := by dsimp [v0]; linarith
    have hv0_sq : v0 ^ 2 = 1 - v0 := by
      dsimp [v0]
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : v0 < binaryParam := golden_lt_binaryParam
    nlinarith

/-! ### 2. The Binary Counterexample Markov Matrix -/

/-- The explicit strictly positive binary stochastic matrix
`P = [[v, 1 - v], [1 - v³, v³]]` from Section III.B. -/
def binaryCounterexample : PosMarkov 2 where
  P := ![![binaryParam, 1 - binaryParam], ![1 - binaryParam ^ 3, binaryParam ^ 3]]
  hs := le_refl 2
  pos := fun i j => by
    have hv0 := binaryParam_pos
    have hv1 := binaryParam_lt_one
    have hcube : binaryParam ^ 3 < 1 := pow_lt_one₀ (le_of_lt hv0) hv1 (by norm_num)
    fin_cases i <;> fin_cases j <;> simp
    · exact hv0
    · linarith
    · linarith
    · exact pow_pos hv0 3
  row_sum := fun i => by
    fin_cases i <;> simp [Fin.sum_univ_two]

/-- Span `d = -log v > 0`. -/
def binarySpan : ℝ := -Real.log binaryParam

lemma binarySpan_pos : 0 < binarySpan := by
  unfold binarySpan
  linarith [Real.log_neg binaryParam_pos binaryParam_lt_one]

/-- `binaryCounterexample` is lattice with span `d = -log v`. -/
theorem binaryCounterexample_isLattice :
    binaryCounterexample.IsLattice binarySpan := by
  refine ⟨binarySpan_pos, ?_⟩
  apply le_antisymm
  · rw [PosMarkov.cycleCostGroup, AddSubgroup.closure_le]
    rintro c ⟨m, hm, v, rfl⟩
    -- Define potential `φ(0) = 0`, `φ(1) = -log(1 - v)` so every edge cost is
    -- `φ(j) - φ(i) + k_{ij} d`.
    let φ : Fin 2 → ℝ := ![0, -Real.log (1 - binaryParam)]
    let kInt : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![3, 3]]
    have hedge : ∀ i j : Fin 2,
        binaryCounterexample.cost i j = φ j - φ i + (kInt i j : ℝ) * binarySpan := by
      have hv0 := binaryParam_pos
      have hv1 := binaryParam_lt_one
      have h1v : 0 < 1 - binaryParam := by linarith
      have h1v3 : 0 < 1 - binaryParam ^ 3 := by
        linarith [pow_lt_one₀ (le_of_lt hv0) hv1 (by norm_num : (3 : ℕ) ≠ 0)]
      have hlog3 : Real.log (binaryParam ^ 3) = 3 * Real.log binaryParam := by
        rw [Real.log_pow]; push_cast; ring
      have hlog_prod : Real.log (1 - binaryParam) + Real.log (1 - binaryParam ^ 3) =
          3 * Real.log binaryParam := by
        rw [← Real.log_mul h1v.ne' h1v3.ne', binaryParam_eq, hlog3]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [PosMarkov.cost, binaryCounterexample, binarySpan, φ, kInt]
      linarith
    have hsum : ∑ t : Fin m, binaryCounterexample.cost (v t) (v ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) =
        ((∑ t : Fin m, kInt (v t) (v ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) : ℤ) : ℝ) * binarySpan := by
      simp_rw [hedge]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Int.cast_sum]
      have htele : ∑ t : Fin m, (φ (v ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) - φ (v t)) = 0 := by
        rw [Finset.sum_sub_distrib]
        let e : Fin m ≃ Fin m :=
          { toFun := fun t => ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩
            invFun := fun t => ⟨(t.val + m - 1) % m, Nat.mod_lt _ hm⟩
            left_inv := fun t => by
              ext; dsimp
              have ht := t.isLt
              by_cases h : t.val + 1 < m
              · rw [Nat.mod_eq_of_lt h]
                have : t.val + 1 + m - 1 = t.val + m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
              · have hEq : t.val + 1 = m := by omega
                rw [hEq, Nat.mod_self, zero_add]
                have : m - 1 < m := by omega
                rw [Nat.mod_eq_of_lt this]; omega
            right_inv := fun t => by
              ext; dsimp
              have ht := t.isLt
              by_cases h : t.val = 0
              · rw [h, zero_add]
                have hlt : m - 1 < m := by omega
                rw [Nat.mod_eq_of_lt hlt]
                have hadd : m - 1 + 1 = m := by omega
                rw [hadd, Nat.mod_self]
              · have h1 : t.val + m - 1 = (t.val - 1) + m := by omega
                have hlt1 : t.val - 1 < m := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
                have hadd : t.val - 1 + 1 = t.val := by omega
                rw [hadd, Nat.mod_eq_of_lt ht] }
        have hbij : ∑ t : Fin m, φ (v (e t)) = ∑ t : Fin m, φ (v t) :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        exact sub_eq_zero.mpr hbij
      rw [htele, zero_add]
    rw [hsum]
    exact AddSubgroup.mem_zmultiples_iff.mpr
      ⟨∑ t : Fin m, kInt (v t) (v ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩), by rw [zsmul_eq_mul]⟩
  · intro x hx
    rw [AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨k, rfl⟩ := hx
    have hloop : binarySpan ∈ binaryCounterexample.cycleCostGroup := by
      have hmem := binaryCounterexample.cost_loop_mem_cycleCosts 0
      have heq : binaryCounterexample.cost 0 0 = binarySpan := rfl
      rw [heq] at hmem
      exact AddSubgroup.subset_closure hmem
    exact binaryCounterexample.cycleCostGroup.zsmul_mem hloop k

/-! ### 3. Distinct Phases, Nonzero Mark Weights, and First Harmonic Discrepancy -/

/-- The modulo-`d` phase difference `c₁ - c₀` lies strictly in `(d, 2d)`. -/
lemma binaryCounterexample_phase_diff :
    binarySpan < binaryCounterexample.potential 1 - binaryCounterexample.potential 0 ∧
    binaryCounterexample.potential 1 - binaryCounterexample.potential 0 < 2 * binarySpan := by
  have hv0 := binaryParam_pos
  have hv1 := binaryParam_lt_one
  obtain ⟨hlo, hhi⟩ := binaryParam_sep
  have h1v : 0 < 1 - binaryParam := by linarith
  have hlog_lo : 3 * Real.log binaryParam < Real.log (1 - binaryParam) := by
    have := Real.log_lt_log (pow_pos hv0 3) hlo
    rwa [Real.log_pow] at this
  have hlog_hi : Real.log (1 - binaryParam) < 2 * Real.log binaryParam := by
    have := Real.log_lt_log h1v hhi
    rwa [Real.log_pow] at this
  have hp0 : binaryCounterexample.potential 0 = binarySpan := rfl
  have hp1 : binaryCounterexample.potential 1 = -Real.log (1 - binaryParam) := rfl
  rw [hp0, hp1]
  unfold binarySpan at *
  constructor <;> linarith

/-- The unit phase factor `exp(i ω c₀) - exp(i ω c₁)` is strictly nonzero. -/
lemma binaryCounterexample_phase_exp_ne :
    let ω := 2 * Real.pi / binarySpan
    Complex.exp (Complex.I * (ω : ℂ) * (binaryCounterexample.potential 0 : ℂ)) ≠
    Complex.exp (Complex.I * (ω : ℂ) * (binaryCounterexample.potential 1 : ℂ)) := by
  intro ω heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, mul_zero, add_zero, zero_add, Complex.add_im,
    Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, mul_one,
    sub_zero] at him
  -- `ω * (c₀ - c₁) = k * (2 * π)`, so `c₁ - c₀ = (-k) * d`.
  have hω_pos : 0 < ω := div_pos (by positivity) binarySpan_pos
  have hdiff : binaryCounterexample.potential 1 - binaryCounterexample.potential 0 =
      ((-k : ℤ) : ℝ) * binarySpan := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hd : binarySpan ≠ 0 := binarySpan_pos.ne'
    have h1 : (2 * Real.pi / binarySpan) * (binaryCounterexample.potential 0 -
        binaryCounterexample.potential 1) = (k : ℝ) * (2 * Real.pi) := by
      dsimp [ω] at him; linarith
    have h2 : (binaryCounterexample.potential 0 - binaryCounterexample.potential 1) / binarySpan =
        (k : ℝ) := by
      field_simp [h2pi, hd] at h1 ⊢; linarith
    push_cast
    have h3 := (div_eq_iff hd).mp h2
    linarith
  obtain ⟨hlo, hhi⟩ := binaryCounterexample_phase_diff
  rw [hdiff] at hlo hhi
  have hk_gt : (1 : ℝ) < ((-k : ℤ) : ℝ) := by nlinarith [binarySpan_pos]
  have hk_lt : ((-k : ℤ) : ℝ) < (2 : ℝ) := by nlinarith [binarySpan_pos]
  have hk1 : (1 : ℤ) < -k := by exact_mod_cast hk_gt
  have hk2 : -k < (2 : ℤ) := by exact_mod_cast hk_lt
  omega

/-- The mark weights `β_{0,0}` and `β_{1,0}` are nonzero and opposite. -/
lemma binaryCounterexample_beta_ne_zero :
    binaryCounterexample.betaWeight 0 0 ≠ 0 ∧
    binaryCounterexample.betaWeight 1 0 = -binaryCounterexample.betaWeight 0 0 := by
  have hsum := binaryCounterexample.sum_betaWeight 0
  rw [Fin.sum_univ_two] at hsum
  have hopp : binaryCounterexample.betaWeight 1 0 = -binaryCounterexample.betaWeight 0 0 := by
    linarith
  refine ⟨?_, hopp⟩
  intro h0
  have h1 : binaryCounterexample.betaWeight 1 0 = 0 := by linarith
  have hvg0 : binaryCounterexample.matVG 0 0 = 0 := by
    unfold PosMarkov.betaWeight at h0
    have hw := (binaryCounterexample.weightW_pos 0).ne'
    have hh := binaryCounterexample.entropyRate_pos.ne'
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hh)).resolve_left hw
  have hvg1 : binaryCounterexample.matVG 1 0 = 0 := by
    unfold PosMarkov.betaWeight at h1
    have hw := (binaryCounterexample.weightW_pos 1).ne'
    have hh := binaryCounterexample.entropyRate_pos.ne'
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hh)).resolve_left hw
  -- Since `U * matVG = (P - 1) * P`, column 0 of `(P - 1) * P` must vanish!
  have hmul : binaryCounterexample.prodU * binaryCounterexample.matVG =
      (binaryCounterexample.matP - 1) * binaryCounterexample.matP := by
    unfold PosMarkov.matVG
    rw [← Matrix.mul_assoc, binaryCounterexample.prodU_mul_prodUInv, Matrix.one_mul]
  have hcol0 : ((binaryCounterexample.matP - 1) * binaryCounterexample.matP) 0 0 = 0 := by
    rw [← hmul, Matrix.mul_apply, Fin.sum_univ_two, hvg0, hvg1]; ring
  -- Yet `((P - 1) * P) 0 0 = (1 - v)(1 - v³ - v) > 0`, contradiction!
  have hval : ((binaryCounterexample.matP - 1) * binaryCounterexample.matP) 0 0 =
      (1 - binaryParam) * (1 - binaryParam ^ 3 - binaryParam) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, PosMarkov.matP, binaryCounterexample]
    ring
  rw [hval] at hcol0
  have hpos1 : 0 < 1 - binaryParam := by linarith [binaryParam_lt_one]
  have hpos2 : 0 < 1 - binaryParam ^ 3 - binaryParam := by linarith [binaryParam_sep.1]
  linarith [mul_pos hpos1 hpos2]

/-- **Section III.B (Binary Starting-State Discrepancy):**
The first Fourier harmonic of the difference `(T₀)₀ - (T₁)₀` is strictly nonzero,
refuting `O(1/m)` initial-state insensitivity of normalized expected tail counts. -/
theorem binary_discrepancy_first_harmonic_ne_zero :
    binaryCounterexample.fourierCoeffMark binarySpan 1 0 0 ≠
    binaryCounterexample.fourierCoeffMark binarySpan 1 1 0 := by
  let ω := 2 * Real.pi / binarySpan
  have hω_ne : ω ≠ 0 := (div_pos (by positivity) binarySpan_pos).ne'
  have hg_ne : PosMarkov.fourierKernel ω ≠ 0 := PosMarkov.fourierKernel_ne_zero hω_ne
  obtain ⟨hβ_ne, hβ_opp⟩ := binaryCounterexample_beta_ne_zero
  have hphase_ne := binaryCounterexample_phase_exp_ne
  let e0 : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (binaryCounterexample.potential 0 : ℂ))
  let e1 : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (binaryCounterexample.potential 1 : ℂ))
  let em0 : ℂ := Complex.exp (-(Complex.I * (ω : ℂ) * (binaryCounterexample.potential 0 : ℂ)))
  let em1 : ℂ := Complex.exp (-(Complex.I * (ω : ℂ) * (binaryCounterexample.potential 1 : ℂ)))
  have he_diff : e0 - e1 ≠ 0 := sub_ne_zero.mpr hphase_ne
  have he_inv_diff : em0 - em1 ≠ 0 := by
    intro h0
    have hinv : e0⁻¹ = e1⁻¹ := by
      simpa [e0, e1, em0, em1, Complex.exp_neg] using sub_eq_zero.mp h0
    exact hphase_ne (inv_injective hinv)
  have hfact : binaryCounterexample.fourierCoeffMark binarySpan 1 0 0 -
      binaryCounterexample.fourierCoeffMark binarySpan 1 1 0 =
      PosMarkov.fourierKernel ω * (e0 - e1) * (em0 - em1) *
        (binaryCounterexample.betaWeight 0 0 : ℂ) := by
    have h00 : Complex.exp (Complex.I * ↑ω * (↑(binaryCounterexample.potential 0) -
        ↑(binaryCounterexample.potential 0))) = e0 * em0 := by
      rw [← Complex.exp_add]; congr 1; ring
    have h01 : Complex.exp (Complex.I * ↑ω * (↑(binaryCounterexample.potential 0) -
        ↑(binaryCounterexample.potential 1))) = e0 * em1 := by
      rw [← Complex.exp_add]; congr 1; ring
    have h10 : Complex.exp (Complex.I * ↑ω * (↑(binaryCounterexample.potential 1) -
        ↑(binaryCounterexample.potential 0))) = e1 * em0 := by
      rw [← Complex.exp_add]; congr 1; ring
    have h11 : Complex.exp (Complex.I * ↑ω * (↑(binaryCounterexample.potential 1) -
        ↑(binaryCounterexample.potential 1))) = e1 * em1 := by
      rw [← Complex.exp_add]; congr 1; ring
    unfold PosMarkov.fourierCoeffMark
    simp only [Int.cast_one, Complex.ofReal_one, one_mul, Fin.sum_univ_two, hβ_opp, Complex.ofReal_neg]
    rw [show (2 * Real.pi / binarySpan : ℝ) = ω from rfl, h00, h01, h10, h11]
    ring
  intro heq
  have hzero : binaryCounterexample.fourierCoeffMark binarySpan 1 0 0 -
      binaryCounterexample.fourierCoeffMark binarySpan 1 1 0 = 0 := sub_eq_zero.mpr heq
  rw [hfact] at hzero
  have hβC : (binaryCounterexample.betaWeight 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_ne
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg_ne he_diff) he_inv_diff) hβC hzero

/-- In `binaryCounterexample`, every entry in column `0` is at least `v > 1/2`, so any
probability row `t` with `t₀ ≥ v` satisfies `∑_i t_i exp(i ω (c_i + log t_i)) ≠ 0`,
which prevents a constant balance fixed point `q ≡ t`. -/
theorem binary_discrepancy_phase_sum_ne_zero {t : Fin 2 → ℝ} (ht : PosMarkov.IsProbVec t)
    (ht0 : binaryParam ≤ t 0) :
    let ω := 2 * Real.pi / binarySpan
    ∑ i : Fin 2, (t i : ℂ) * Complex.exp (Complex.I * (ω : ℂ) *
      ((binaryCounterexample.potential i + Real.log (t i)) : ℂ)) ≠ 0 := by
  intro ω hsum
  rw [Fin.sum_univ_two] at hsum
  have ht1_eq : t 1 = 1 - t 0 := by
    have := ht.2; rw [Fin.sum_univ_two] at this; linarith
  have hnorm0 : ‖(t 0 : ℂ) * Complex.exp (Complex.I * (ω : ℂ) *
      ((binaryCounterexample.potential 0 + Real.log (t 0)) : ℂ))‖ = t 0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.1 0)]
    have hexp : Complex.I * (ω : ℂ) * ((binaryCounterexample.potential 0 + Real.log (t 0)) : ℂ) =
        ((ω * (binaryCounterexample.potential 0 + Real.log (t 0)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm1 : ‖(t 1 : ℂ) * Complex.exp (Complex.I * (ω : ℂ) *
      ((binaryCounterexample.potential 1 + Real.log (t 1)) : ℂ))‖ = t 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.1 1)]
    have hexp : Complex.I * (ω : ℂ) * ((binaryCounterexample.potential 1 + Real.log (t 1)) : ℂ) =
        ((ω * (binaryCounterexample.potential 1 + Real.log (t 1)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have heq : (t 0 : ℂ) * Complex.exp (Complex.I * (ω : ℂ) *
      ((binaryCounterexample.potential 0 + Real.log (t 0)) : ℂ)) =
      -((t 1 : ℂ) * Complex.exp (Complex.I * (ω : ℂ) *
      ((binaryCounterexample.potential 1 + Real.log (t 1)) : ℂ))) := eq_neg_of_add_eq_zero_left hsum
  have hnorms := congrArg norm heq
  rw [norm_neg, hnorm0, hnorm1, ht1_eq] at hnorms
  linarith [half_lt_binaryParam]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
