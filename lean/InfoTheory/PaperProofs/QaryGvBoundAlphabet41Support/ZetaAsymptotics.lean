import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.FejerKernel

open Filter Finset Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- An unbounded genus and a finite positive genus-to-point ratio force
the number of rational places to diverge. -/
theorem rationalPlaceCount_tendsto_atTop (n : ℕ → ℝ) (g : ℕ → ℕ) {γ : ℝ}
    (hγ : 0 < γ) (hn : ∀ k, 0 < n k)
    (hgenus_atTop : Tendsto (fun k => (g k : ℝ)) atTop atTop)
    (hgenus : Tendsto (fun k => (g k : ℝ) / n k) atTop (𝓝 γ)) :
    Tendsto n atTop atTop := by
  let bound := γ + 1
  have hBound : 0 < bound := add_pos hγ zero_lt_one
  have hlt : γ < bound := lt_add_of_pos_right _ zero_lt_one
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hgenus_atTop.eventually (eventually_ge_atTop (bound * b)),
    hgenus.eventually_lt_const hlt] with k hgk hrk
  have hk : (g k : ℝ) < bound * n k := (div_lt_iff₀ (hn k)).mp hrk
  exact ((mul_lt_mul_iff_of_pos_left hBound).mp (hgk.trans_lt hk)).le

/-- The analytic consequences of the zeta identities in Proposition 1. The
trace identity supplies Weil's unit-modulus normalized roots. The logarithmic
zeta identity and the class-number identity are stated at their actual
arguments, with extension degrees indexed starting at one. -/
theorem zetaAsymptotics
    {Q : ℝ} (hQ : 1 < Q) (n : ℕ → ℝ) (g : ℕ → ℕ) (N : ℕ → ℕ → ℝ)
    (Z : ℕ → ℝ → ℝ) (J : ℕ → ℝ) (hn : ∀ k, 0 < n k)
    (hgenus_atTop : Tendsto (fun k => (g k : ℝ)) atTop atTop)
    (hgenus : Tendsto (fun k => (g k : ℝ) / n k) atTop (𝓝 (1 / (Real.sqrt Q - 1))))
    (hpoints : ∀ k j, n k ≤ N k j)
    (root : ∀ k, Fin (2 * g k) → ℂ) (hroot : ∀ k i, Complex.normSq (root k i) = 1)
    (htrace : ∀ k j, N k j - 1 - Q ^ (j + 1) =
      -(Real.sqrt Q ^ (j + 1)) * ∑ i, (root k i ^ (j + 1)).re)
    (hzeta : ∀ k z, z ∈ Ioo 0 (1 / Q) →
      Real.log (Z k z) =
        (∑' j : ℕ, (N k j - 1 - Q ^ (j + 1)) * (z ^ (j + 1) / (j + 1)))
          - Real.log (1 - z) - Real.log (1 - Q * z))
    (hclass : ∀ k,
      Real.log (J k) = (g k : ℝ) * Real.log Q +
        ∑' j : ℕ, (N k j - 1 - Q ^ (j + 1)) * ((1 / Q) ^ (j + 1) / (j + 1))) :
    (∀ j, Tendsto (fun k => N k j / n k) atTop (𝓝 1)) ∧
    (∀ z ∈ Ioo 0 (1 / Q), Tendsto (fun k => Real.log (Z k z) / n k) atTop
      (𝓝 (-Real.log (1 - z)))) ∧
    Tendsto (fun k => Real.log (J k) / n k) atTop
      (𝓝 ((1 / (Real.sqrt Q - 1)) * Real.log Q - Real.log (1 - 1 / Q))) := by
  let c (k j : ℕ) := (N k j - 1 - Q ^ (j + 1)) / n k
  let l (k j : ℕ) := 1 - (1 + Q ^ (j + 1)) / n k
  let x := 1 / Real.sqrt Q
  have hQ0 : 0 < Q := by linarith
  have hs : 1 < Real.sqrt Q := by
    nlinarith [Real.sq_sqrt hQ0.le, Real.sqrt_nonneg Q]
  have hn_atTop := rationalPlaceCount_tendsto_atTop n g
    (one_div_pos.mpr (sub_pos.mpr hs)) hn hgenus_atTop hgenus
  have hx : 0 < x := one_div_pos.mpr (by linarith)
  have hx' : x < 1 := (div_lt_one (by linarith : 0 < Real.sqrt Q)).mpr hs
  have hweightlim : Tendsto (fun r => ∑ j ∈ range r, fejerWeight x r j) atTop
      (𝓝 (1 / (Real.sqrt Q - 1))) := by
    have he : x / (1 - x) = 1 / (Real.sqrt Q - 1) := by
      dsimp [x]
      field_simp
      <;> ring
    rw [← he]
    exact fejerWeight_sum_tendsto hx.le hx'
  have hl (j : ℕ) : Tendsto (fun k => l k j) atTop (𝓝 1) := by
    simpa only [l, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hn_atTop :
        Tendsto (fun k => (1 + Q ^ (j + 1)) / n k) atTop (𝓝 0))
  have hcl (k j : ℕ) : l k j ≤ c k j := by
    dsimp [l, c]
    rw [le_div_iff₀ (hn k), sub_mul, one_mul, div_mul_cancel₀ _ (hn k).ne']
    linarith [hpoints k j]
  have hbound (k r : ℕ) : ∑ j ∈ range r, fejerWeight x r j * c k j ≤ (g k : ℝ) / n k :=
    fejerBoundOfTrace hQ (hn k) (root k) (hroot k) (c k)
      (fun j => by dsimp [c]; rw [htrace]) r
  have hlim (j : ℕ) : Tendsto (fun k => c k j) atTop (𝓝 1) :=
    fejerCoefficientLimit
      (fun r j => mul_nonneg (le_max_left _ _) (pow_nonneg hx.le _))
      hcl hl hgenus hbound hweightlim
      (fun j => ⟨x^(j+1), pow_pos hx _, fejerWeight_tendsto x j⟩) j
  have hcorr (j : ℕ) : Tendsto (fun k => (1 + Q ^ (j + 1)) / n k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn_atTop
  have hdom (k j : ℕ) : |c k j| ≤ 2 * ((g k : ℝ) / n k) * (Real.sqrt Q) ^ (j + 1) := by
    have he (i : Fin (2 * g k)) : ‖root k i‖ = 1 := by
      have hu := hroot k i
      rw [Complex.normSq_eq_norm_sq] at hu
      nlinarith [norm_nonneg (root k i)]
    have hl (i : Fin (2 * g k)) : |(root k i ^ (j + 1)).re| ≤ 1 := by
      calc
        _ ≤ ‖root k i ^ (j + 1)‖ := Complex.abs_re_le_norm _
        _ = 1 := by rw [norm_pow, he, one_pow]
    have hsum : |∑ i, (root k i ^ (j + 1)).re| ≤ (2 * g k : ℕ) := by
      calc
        _ ≤ ∑ i, |(root k i ^ (j + 1)).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (2 * g k), (1 : ℝ) := sum_le_sum (fun i _ => hl i)
        _ = _ := by simp
    dsimp only [c]
    rw [htrace, abs_div, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg (by positivity) _),
      abs_of_pos (hn k), div_le_iff₀ (hn k)]
    have hm := mul_le_mul_of_nonneg_left hsum (pow_nonneg (Real.sqrt_nonneg Q) (j + 1))
    push_cast at hm
    rw [show 2 * ((g k : ℝ) / n k) * (Real.sqrt Q) ^ (j + 1) * n k =
      Real.sqrt Q ^ (j + 1) * (2 * (g k : ℝ)) by
        field_simp [(hn k).ne']
        <;> ring]
    exact hm
  have hP {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / Q) :
      Tendsto (fun k => ∑' j : ℕ, c k j * (z ^ (j + 1) / (j + 1))) atTop
        (𝓝 (-Real.log (1 - z))) := by
    apply logNumerator_tendsto hQ hz _ hgenus hlim hdom
    exact (mul_le_mul_of_nonneg_right hz' (Real.sqrt_nonneg _)).trans_lt (by
      have he : (1 / Q) * Real.sqrt Q = x := by
        dsimp [x]
        field_simp
        nlinarith [Real.sq_sqrt hQ0.le]
      rw [he]
      exact hx')
  have heq (k : ℕ) (z : ℝ) :
      (∑' j : ℕ, (N k j - 1 - Q ^ (j + 1)) * (z ^ (j + 1) / (j + 1))) / n k =
        ∑' j : ℕ, c k j * (z ^ (j + 1) / (j + 1)) := by
    rw [← tsum_div_const]
    congr 1
    ext j
    dsimp only [c]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro j
    convert (hlim j).add (hcorr j) using 1
    · ext k
      dsimp [c]
      ring
    · simp
  · intro z hz
    have hz0 : Tendsto (fun k => Real.log (1 - z) / n k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn_atTop
    have hz1 : Tendsto (fun k => Real.log (1 - Q * z) / n k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn_atTop
    have h := ((hP hz.1.le hz.2.le).sub hz0).sub hz1
    convert h using 1
    · ext k
      rw [hzeta k z hz, sub_div, sub_div, heq]
    · simp
  · have h : Tendsto (fun k => (g k : ℝ) / n k * Real.log Q +
        ∑' j : ℕ, c k j * ((1 / Q) ^ (j + 1) / (j + 1))) atTop
      (𝓝 ((1 / (Real.sqrt Q - 1)) * Real.log Q + (-Real.log (1 - 1 / Q)))) :=
      (hgenus.mul_const _).add (hP (by positivity) le_rfl)
    convert h using 1
    · ext k
      rw [hclass, add_div, heq]
      ring

open Lean in
run_cmd do
  for result in #[``fejerCoefficientLimit, ``fejerWeight_pos, ``fejerWeight_tendsto,
      ``fejerWeight_sum_tendsto, ``logNumerator_tendsto, ``fejerKernelIdentity,
      ``fejerBoundOfTrace, ``rationalPlaceCount_tendsto_atTop, ``zetaAsymptotics] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
