import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryPairTriple
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Digraph
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Peeling

/-!
# Theorem 1(a): binary equal-eigenvalue short-pair converse

Finite-blocklength form: if the gap condition
`32 ε (n+1)^{1+2d²} e^{κ_u d₀ n v} ≤ 1` holds, every subcode `U` of an equal-weight code with
maximal error `≤ ε` satisfies
`∑_{i ≠ j ∈ U, d_H(i,j) ≤ n v} z^{d_H(i,j)} ≤ 32 (n+1)^{1+d²} |U| ε`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {d : ℕ} (W : CQChannel Bool d) {n M : ℕ}

lemma Code.one_sub_meas_psd {X : Type*} [Fintype X] [DecidableEq X] {W : CQChannel X d}
    (C : Code W n M) (V : Finset (Fin M)) : (1 - ∑ i ∈ V, C.meas i).PosSemidef := by
  have h : 1 - ∑ i ∈ V, C.meas i = ∑ i ∈ Finset.univ \ V, C.meas i := by
    rw [← C.meas_sum, ← Finset.sum_sdiff (Finset.subset_univ V)]; abel
  rw [h]
  exact Matrix.posSemidef_sum _ fun i _ => C.meas_psd i

lemma Code.errProb_eq {X : Type*} [Fintype X] [DecidableEq X] {W : CQChannel X d}
    (C : Code W n M) (i : Fin M) :
    ((1 - C.meas i) * prodState W (C.word i)).trace.re = C.errProb i := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
  unfold Code.errProb
  congr 1
  rw [prodState_eq_tensor, trace_tensorMat]
  simp [W.trace_one]

lemma Code.errProb_nonneg {X : Type*} [Fintype X] [DecidableEq X] {W : CQChannel X d}
    (C : Code W n M) (i : Fin M) : 0 ≤ C.errProb i := by
  rw [← C.errProb_eq]
  have h1 : (1 - C.meas i).PosSemidef := by
    have := C.one_sub_meas_psd {i}; simpa using this
  have h2 : (prodState W (C.word i)).PosSemidef := by
    rw [prodState_eq_tensor]
    exact (prodState_psd W (C.word i))
  exact trace_mul_re_nonneg h1 h2

lemma Code.errProb_le_maxErr {X : Type*} [Fintype X] [DecidableEq X] {W : CQChannel X d}
    (C : Code W n M) (i : Fin M) : C.errProb i ≤ C.maxErr :=
  le_ciSup (Set.finite_range _).bddAbove i

lemma Code.maxErr_nonneg {X : Type*} [Fintype X] [DecidableEq X] {W : CQChannel X d}
    (C : Code W n M) : 0 ≤ C.maxErr :=
  Real.iSup_nonneg fun i => C.errProb_nonneg i

/-- Exponent inequality behind the gap condition. -/
lemma gap_exponent {r m α β κ : ℝ} (hr : 0 ≤ r) (hm0 : 0 ≤ m) (hm : m ≤ 2 * r)
    (hβ : β ≤ α / 2) (hκ1 : 1 + α ≤ κ) (hκ2 : 2 + α / 2 + β ≤ κ) :
    r + min m r + ((r - m / 2) * α + m * β) ≤ κ * r := by
  rcases le_total m r with h | h
  · rw [min_eq_left h]
    by_cases hc : 1 - α / 2 + β ≤ 0
    · nlinarith
    · push Not at hc; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- **Theorem 1(a)**, finite-blocklength form. -/
theorem binary_short_pair (hz0 : 0 < zB W) (hz1 : zB W < 1) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ 1 / 2) (C : Code W n M) (hw : ∀ i j, hwt (C.word i) = hwt (C.word j))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : C.maxErr ≤ ε) (v : ℝ)
    (hgap : 32 * ε * ((n : ℝ) + 1) ^ (1 + 2 * (d * d)) *
      Real.exp (kappaU W u * d0B W * (n * v)) ≤ 1)
    (U : Finset (Fin M)) :
    ∑ i ∈ U, ∑ j ∈ U.erase i,
      (if (hamD (C.word i) (C.word j) : ℝ) ≤ n * v then zB W ^ hamD (C.word i) (C.word j) else 0)
      ≤ 32 * ((n : ℝ) + 1) ^ (1 + d * d) * U.card * ε := by
  set z := zB W
  set d0 := d0B W
  have hd0 : 0 < d0 := by
    show 0 < -Real.log (zB W); have := Real.log_neg hz0 hz1; linarith
  have hexpz : ∀ k : ℕ, Real.exp (-(d0 * k)) = z ^ k := by
    intro k
    rw [show -(d0 * k) = (k : ℝ) * Real.log z by simp [d0, d0B, z]; ring, Real.exp_nat_mul,
      Real.exp_log hz0]
  set Mv := Mu W u
  set Nv := Nu W u
  have hM : 0 < Mv := lt_of_lt_of_le hz0 (Mu_ge W u hz0.le)
  have hN : 0 < Nv := lt_of_lt_of_le hz0 (Nu_ge W u hz0.le)
  have hNM : Real.log Nv ≤ Real.log Mv / 2 := by
    have := Real.log_le_log (by positivity) (Nu_sq_le_Mu W hu0 hu)
    rw [Real.log_pow] at this; push_cast at this; linarith
  set κ := kappaU W u
  have hκ0 : 0 ≤ κ := le_trans (by norm_num) (kappaU_ge_half W u hz0 hz1)
  -- data for the abstract peeling lemma
  set D : Fin M → Fin M → ℝ := fun i j => d0 * hamD (C.word i) (C.word j)
  have hD : ∀ i j, D i j = D j i := fun i j => by simp only [D, hamD_comm]
  set Vals : Finset ℝ := (Finset.range (n + 1)).image (fun k : ℕ => d0 * k)
  have hVals : ∀ i j, i ≠ j → D i j ∈ Vals := fun i j _ =>
    Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (hamD_le _ _)), rfl⟩
  have hValsCard : (Vals.card : ℝ) ≤ n + 1 := by
    have := Finset.card_image_le (s := Finset.range (n + 1)) (f := fun k : ℕ => d0 * k)
    rw [Finset.card_range] at this; exact_mod_cast this
  let Ω := ↥(evals W n)
  set μ : Ω → ℝ := fun ω => (ω : ℝ)
  set P : Fin M → Ω → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    fun i ω => eqProj W (C.word i) ω
  set c : ℝ := 1 / ((n : ℝ) + 1) ^ (d * d)
  have hc : 0 < c := by positivity
  have hA : ∀ i j, i ≠ j → c * Real.exp (-D i j) ≤ pairW μ P i j := by
    intro i j _
    have h := pair_lower W (C.word i) (C.word j) (hw i j)
    rw [affProd_eq_pow] at h
    have hpw : pairW μ P i j = ∑ ω ∈ evals W n,
        ω * (eqProj W (C.word i) ω * eqProj W (C.word j) ω).trace.re := by
      unfold pairW
      exact Finset.sum_coe_sort (evals W n) (fun ω : ℝ =>
        ω * (eqProj W (C.word i) ω * eqProj W (C.word j) ω).trace.re)
    rw [hpw, hexpz]
    rw [show c * z ^ hamD (C.word i) (C.word j) = z ^ hamD (C.word i) (C.word j) /
      ((n : ℝ) + 1) ^ (d * d) by simp [c]; ring, div_le_iff₀ (by positivity)]
    linarith
  have hDg : ∀ (V : Finset (Fin M)) (N : Fin M → Finset (Fin M)), (∀ i ∈ V, N i ⊆ V ∧ i ∉ N i) →
      ∑ i ∈ V, ∑ j ∈ N i, pairW μ P i j ≤
        √(V.card * ε * ∑ i ∈ V, ∑ j ∈ N i, pairW μ P i j) +
        √(V.card * ε * (∑ i ∈ V, ∑ j ∈ N i, pairW μ P i j +
          ∑ i ∈ V, ∑ j ∈ N i, ∑ k ∈ (N i).erase j, tripW μ P i j k)) := by
    intro V N hN
    exact digraph_ineq V C.meas (fun i _ => C.meas_psd i) (C.one_sub_meas_psd V) μ
      (fun ω => evals_nonneg W ω.2) P (fun i ω => eqProj_herm W _ _)
      (fun i ω => eqProj_idem W _ _) (fun i => prodState W (C.word i))
      (fun i => by
        rw [prodState_eq_sum]
        exact (Finset.sum_coe_sort (evals W n) (fun ω => ((ω : ℂ)) • eqProj W (C.word i) ω)).symm)
      ε (fun i _ => by rw [C.errProb_eq]; exact (C.errProb_le_maxErr i).trans hε) N hN
  set Θ : ℝ → ℝ → ℝ := fun r m =>
    if m ≤ 2 * r then Real.exp (((r - m / 2) * Real.log Mv + m * Real.log Nv) / d0) else 0
  have hΘ : ∀ r m, 0 ≤ Θ r m := fun r m => by
    simp only [Θ]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hJ : ∀ i j k, j ≠ k → D i j = D i k → tripW μ P i j k ≤ Θ (D i j) (D j k) := by
    intro i j k _ hijk
    have hr : hamD (C.word i) (C.word j) = hamD (C.word i) (C.word k) := by
      have := mul_left_cancel₀ hd0.ne' hijk; exact_mod_cast this
    have hcount := nSing_count (C.word i) (C.word j) (C.word k)
    have htw : tripW μ P i j k = ∑ ω ∈ evals W n, ω *
        ‖(eqProj W (C.word i) ω * eqProj W (C.word j) ω * eqProj W (C.word k) ω).trace‖ := by
      unfold tripW
      exact Finset.sum_coe_sort (evals W n) (fun ω : ℝ => ω *
        ‖(eqProj W (C.word i) ω * eqProj W (C.word j) ω * eqProj W (C.word k) ω).trace‖)
    rw [htw]
    refine (triple_upper W u (C.word i) (C.word j) (C.word k)).trans (le_of_eq ?_)
    set r := hamD (C.word i) (C.word j)
    set m := hamD (C.word j) (C.word k)
    set s := nSing (C.word i) (C.word j) (C.word k)
    have h2 : 2 * s + m = 2 * r := by rw [hcount, ← hr]; ring
    simp only [Θ, D]
    rw [if_pos (by
      have : (m : ℝ) ≤ 2 * r := by exact_mod_cast (show m ≤ 2 * r by omega)
      nlinarith)]
    have hs : (r : ℝ) - m / 2 = s := by
      have : (2 * s + m : ℝ) = 2 * r := by exact_mod_cast h2
      linarith
    rw [show (d0 * r - d0 * m / 2) * Real.log Mv + d0 * m * Real.log Nv =
      d0 * ((r - m / 2) * Real.log Mv + m * Real.log Nv) by ring, mul_div_cancel_left₀ _ hd0.ne',
      hs, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hM, Real.exp_log hN]
  set vmax := d0 * (n * v)
  have hGap : ∀ r ∈ Vals, r ≤ vmax →
      32 * ε / c ^ 2 * ∑ m ∈ Vals, Real.exp (r + min m r) * Θ r m ≤ 1 := by
    intro r hr hrv
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
    have hterm : ∀ m ∈ Vals, Real.exp (d0 * k + min m (d0 * k)) * Θ (d0 * k) m ≤
        Real.exp (κ * vmax) := by
      intro m hm
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm
      simp only [Θ]
      split_ifs with hjk
      · rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hk0 : (0 : ℝ) ≤ d0 * k := by positivity
        have e := gap_exponent (r := d0 * k) (m := d0 * j) (α := Real.log Mv / d0)
          (β := Real.log Nv / d0) (κ := κ) hk0 (by positivity) hjk
          (by rw [div_div, div_le_div_iff₀ hd0 (by positivity)]; nlinarith [hNM, hd0])
          (le_max_left _ _) (by
            have := le_max_right (1 + Real.log Mv / d0)
              (2 + (Real.log Mv / 2 + Real.log Nv) / d0)
            calc 2 + Real.log Mv / d0 / 2 + Real.log Nv / d0
                = 2 + (Real.log Mv / 2 + Real.log Nv) / d0 := by ring
              _ ≤ κ := this)
        calc d0 * k + min (d0 * j) (d0 * k) +
              ((d0 * k - d0 * j / 2) * Real.log Mv + d0 * j * Real.log Nv) / d0
            = d0 * k + min (d0 * j) (d0 * k) + ((d0 * k - d0 * j / 2) * (Real.log Mv / d0) +
              d0 * j * (Real.log Nv / d0)) := by field_simp
          _ ≤ κ * (d0 * k) := e
          _ ≤ κ * vmax := mul_le_mul_of_nonneg_left hrv hκ0
      · rw [mul_zero]; exact (Real.exp_pos _).le
    calc 32 * ε / c ^ 2 * ∑ m ∈ Vals, Real.exp (d0 * k + min m (d0 * k)) * Θ (d0 * k) m
        ≤ 32 * ε / c ^ 2 * ∑ _m ∈ Vals, Real.exp (κ * vmax) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = 32 * ε * ((n : ℝ) + 1) ^ (2 * (d * d)) * Vals.card * Real.exp (κ * vmax) := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp only [c]; field_simp; ring
      _ ≤ 32 * ε * ((n : ℝ) + 1) ^ (2 * (d * d)) * ((n : ℝ) + 1) * Real.exp (κ * vmax) := by
          gcongr
      _ = 32 * ε * ((n : ℝ) + 1) ^ (1 + 2 * (d * d)) * Real.exp (κ * d0 * (n * v)) := by
          rw [pow_add, pow_one]; simp only [vmax]; ring_nf
      _ ≤ 1 := hgap
  have key := peeling_short_pair D hD Vals hVals (pairW μ P) (tripW μ P) c ε hc hε0 hA hDg Θ hΘ
    hJ vmax hGap U
  have hconv : ∀ i j, (if D i j ≤ vmax then Real.exp (-D i j) else 0) =
      (if (hamD (C.word i) (C.word j) : ℝ) ≤ n * v then z ^ hamD (C.word i) (C.word j) else 0) := by
    intro i j
    simp only [D, vmax, hexpz]
    congr 1
    exact propext (mul_le_mul_iff_of_pos_left hd0)
  simp only [hconv] at key
  refine key.trans ?_
  calc (Vals.card : ℝ) * (2 * U.card * (16 * ε / c))
      ≤ ((n : ℝ) + 1) * (2 * U.card * (16 * ε / c)) :=
        mul_le_mul_of_nonneg_right hValsCard (by positivity)
    _ = 32 * ((n : ℝ) + 1) ^ (1 + d * d) * U.card * ε := by
        simp only [c]; rw [pow_add, pow_one]; field_simp; ring

end InfoTheory.PaperProofs.CqChannelLowRateReliability
