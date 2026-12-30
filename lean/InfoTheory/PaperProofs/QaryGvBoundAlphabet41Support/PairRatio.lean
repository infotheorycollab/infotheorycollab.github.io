import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- A coefficient of a nonnegative convergent divisor generating function
is bounded by the generating function at any positive evaluation point. -/
theorem coefficient_le_evaluation (a : ℕ → ℝ) {z : ℝ} (hz : 0 < z)
    (ha : ∀ k, 0 ≤ a k) (hsum : Summable (fun k => a k * z ^ k)) (k : ℕ) :
    a k ≤ (∑' j, a j * z ^ j) / z ^ k :=
  (le_div_iff₀ (pow_pos hz k)).mpr
    (hsum.le_tsum k (fun j _ => mul_nonneg (ha j) (pow_nonneg hz.le j)))

/-- The coordinate weight with a factor for equality of the entire depth-`r`
jet. Lemma 1(c) uses `r = 2`. -/
noncomputable def pairTilt (Q θ : ℝ) (r v : ℕ) : ℝ :=
  Real.exp ((v : ℝ) * (-θ)) *
    ((1 - 1 / Q) / (1 - Real.exp (-θ) / Q)) ^ (if v = r then 1 else 0 : ℕ)

theorem pairTilt_product {n : ℕ} (v : Fin n → ℕ) (Q θ : ℝ) (r : ℕ) :
    (∏ i, pairTilt Q θ r (v i)) =
      Real.exp ((∑ i, (v i : ℝ)) * (-θ)) *
      ((1 - 1 / Q) / (1 - Real.exp (-θ) / Q)) ^ ((univ.filter (fun i => v i = r)).card) := by
  simp only [pairTilt, prod_mul_distrib, ← Real.exp_sum, ← sum_mul, prod_pow_eq_pow_sum,
    card_filter]

/-- The product of inverse conditional shell sizes for Lemma 1(b). -/
theorem inverseJetShellProduct {Q n : ℕ} (hQ : 1 < Q) (v : Fin n → ℕ) (hv : ∀ i, v i ≤ 2) :
    let s := ∑ i, v i
    let r := (univ.filter (fun i => v i = 2)).card
    (∏ i, ((if v i = 0 then ((Q - 1) * Q : ℕ)
      else if v i = 1 then Q - 1 else 1 : ℕ) : ℝ)⁻¹) =
      ((Q : ℝ) ^ s / (Q : ℝ) ^ (2 * n)) / (1 - 1 / (Q : ℝ)) ^ (n - r) := by
  dsimp only
  let B : ℝ := 1 - 1 / Q
  let s := ∑ i, v i
  let r := (univ.filter (fun i => v i = 2)).card
  have hQ' : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hQ₀ := zero_lt_one.trans hQ'
  have hB : 0 < B := sub_pos.mpr ((div_lt_one hQ₀).mpr hQ')
  have hpoint (i : Fin n) : ((if v i = 0 then ((Q - 1) * Q : ℕ)
      else if v i = 1 then Q - 1 else 1 : ℕ) : ℝ) =
      (Q : ℝ) ^ (2 - v i) * B ^ (if v i = 2 then 0 else 1 : ℕ) := by
    have hi := hv i
    obtain h | h | h : v i = 0 ∨ v i = 1 ∨ v i = 2 := by omega
    all_goals
      simp [h, B, Nat.cast_sub (show 1 ≤ Q by omega)]
      <;> field_simp [hQ₀.ne']
      <;> ring
  have hs : (∑ i, (2 - v i : ℕ)) = 2 * n - s := by
    have he : (∑ i, (2 - v i : ℕ)) + s = 2 * n := by
      dsimp only [s]
      rw [← sum_add_distrib]
      trans ∑ _i : Fin n, (2 : ℕ)
      · exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hv i)
      · simp [Nat.nsmul_eq_mul, mul_comm]
    omega
  have hsr : s ≤ 2 * n := by
    calc
      _ ≤ ∑ _i : Fin n, (2 : ℕ) := sum_le_sum fun i _ => hv i
      _ = _ := by simp [Nat.nsmul_eq_mul, mul_comm]
  have hr : (∑ i : Fin n, if v i = 2 then (0 : ℕ) else 1) = n - r := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => v i = 2)
    rw [card_univ, Fintype.card_fin] at h
    have he : (∑ i : Fin n, if v i = 2 then (0 : ℕ) else 1) =
        (univ.filter (fun i => v i ≠ 2)).card := by
      rw [card_filter]
      exact sum_congr rfl fun i _ => by by_cases hi : v i = 2 <;> simp [hi]
    change r + (univ.filter (fun i => v i ≠ 2)).card = n at h
    rw [he]
    omega
  change _ = ((Q : ℝ) ^ s / (Q : ℝ) ^ (2 * n)) / B ^ (n - r)
  simp only [hpoint, prod_inv_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, hs, hr]
  rw [pow_sub₀ _ hQ₀.ne' hsr]
  field_simp [hQ₀.ne', hB.ne']
  <;> ring

/-- The scalar cancellation in Lemma 1(c) is exact at each blocklength,
before taking asymptotics. Here the deficit coefficient has index `m-s`. -/
theorem pairRatio_factorization {Q θ : ℝ} (hQ : 1 < Q) (hθ : 0 < θ)
    {n m s r : ℕ} (hs : s ≤ m) (hr : r ≤ n) :
    let z := Real.exp (-θ) / Q
    (z ^ (m - s))⁻¹ * (1 - z) ^ (n - r) *
      (Q ^ s / Q ^ (2 * n)) / (1 - 1 / Q) ^ (n - r) =
    (Q ^ m / Q ^ (2 * n)) * Real.exp ((m : ℝ) * θ) *
      ((1 - z) / (1 - 1 / Q)) ^ n *
      (Real.exp ((s : ℝ) * (-θ)) * ((1 - 1 / Q) / (1 - z)) ^ r) := by
  dsimp only
  let z := Real.exp (-θ) / Q
  let B := 1 - 1 / Q
  let A := 1 - z
  change (z ^ (m - s))⁻¹ * A ^ (n - r) * (Q ^ s / Q ^ (2 * n)) / B ^ (n - r) =
    (Q ^ m / Q ^ (2 * n)) * Real.exp ((m : ℝ) * θ) * (A / B) ^ n *
      (Real.exp ((s : ℝ) * (-θ)) * (B / A) ^ r)
  have hQ₀ : 0 < Q := by linarith
  have hB : 0 < B := sub_pos.mpr ((div_lt_one hQ₀).mpr hQ)
  have hA : 0 < A := by
    apply sub_pos.mpr
    apply (div_lt_one hQ₀).mpr
    exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ)).trans hQ
  have hz : z⁻¹ = Q * Real.exp θ := by
    dsimp [z]
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hpow : (z ^ (m - s))⁻¹ * Q ^ s =
      Q ^ m * Real.exp ((m : ℝ) * θ) * Real.exp ((s : ℝ) * (-θ)) := by
    have hexp : Real.exp (((m - s : ℕ) : ℝ) * θ) =
        Real.exp ((m : ℝ) * θ) * Real.exp ((s : ℝ) * (-θ)) := by
      rw [Nat.cast_sub hs, ← Real.exp_add]
      congr 1
      ring
    rw [← inv_pow, hz, mul_pow, ← Real.exp_nat_mul, hexp]
    calc
      _ = (Q ^ (m - s) * Q ^ s) * Real.exp ((m : ℝ) * θ) *
          Real.exp ((s : ℝ) * (-θ)) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hs]
  have hpref : A ^ (n - r) / B ^ (n - r) =
      (A / B) ^ n * (B / A) ^ r := by
    rw [← div_pow, pow_sub₀ _ (div_pos hA hB).ne' hr, ← inv_pow, inv_div]
  calc
    _ = ((z ^ (m - s))⁻¹ * Q ^ s) / Q ^ (2 * n) * (A ^ (n - r) / B ^ (n - r)) := by ring
    _ = _ := by rw [hpow, hpref]; ring

/-- The profile-independent prefactor after substituting the evaluation
point into the coefficient estimate. -/
noncomputable def pairRatioPrefactor (Q θ Z J : ℝ) (n m : ℕ) : ℝ :=
  let z := Real.exp (-θ) / Q
  (Q - 1) / J * Z * (Q ^ m / Q ^ (2 * n)) * Real.exp ((m : ℝ) * θ) *
    ((1 - z) / (1 - 1 / Q)) ^ n

/-- The finite coefficient estimate for a feasible prefix profile,
before taking the common prefactor to its limit. -/
theorem pairRatio_coefficient_bound {Q θ Z J : ℝ} (hQ : 1 < Q) (hθ : 0 < θ)
    (hJ : 0 < J) {n m s r : ℕ} (hs : s ≤ m) (hr : r ≤ n)
    (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) :
    let z := Real.exp (-θ) / Q
    Summable (fun j => A j * z ^ j) →
    (∑' j, A j * z ^ j) = Z * (1 - z) ^ (n - r) →
    (Q - 1) / J * A (m - s) * (Q ^ s / Q ^ (2 * n)) / (1 - 1 / Q) ^ (n - r) ≤
      pairRatioPrefactor Q θ Z J n m *
        (Real.exp ((s : ℝ) * (-θ)) * ((1 - 1 / Q) / (1 - z)) ^ r) := by
  dsimp only
  intro hsum hZ
  let z := Real.exp (-θ) / Q
  let B := 1 - 1 / Q
  have hQ₀ := zero_lt_one.trans hQ
  have hB : 0 < B := sub_pos.mpr ((div_lt_one hQ₀).mpr hQ)
  have hz : 0 < z := div_pos (Real.exp_pos _) hQ₀
  have hc : A (m - s) ≤ Z * (1 - z) ^ (n - r) / z ^ (m - s) := by
    rw [← hZ]
    exact coefficient_le_evaluation A hz hA hsum _
  have hfactor := pairRatio_factorization hQ hθ hs hr
  calc
    _ ≤ (Q - 1) / J * (Z * (1 - z) ^ (n - r) / z ^ (m - s)) *
        (Q ^ s / Q ^ (2 * n)) / B ^ (n - r) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (div_nonneg (sub_nonneg.mpr hQ.le) hJ.le))
        (div_nonneg (pow_nonneg hQ₀.le _) (pow_nonneg hQ₀.le _))) (pow_nonneg hB.le _)
    _ = (Q - 1) / J * Z * ((z ^ (m - s))⁻¹ * (1 - z) ^ (n - r) *
        (Q ^ s / Q ^ (2 * n)) / B ^ (n - r)) := by ring
    _ = _ := by
      change (Q - 1) / J * Z * _ = _
      rw [hfactor]
      unfold pairRatioPrefactor
      ring

/-- The normalized log-prefactor in Lemma 1(c), with the two zeta
limits from Proposition 1 written at the required arguments. -/
theorem pairRatio_prefactor_tendsto {Q θ a γ : ℝ} (n m Z J : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun k => m k / n k) atTop (𝓝 a)) :
    let z := Real.exp (-θ) / Q
    (Tendsto (fun k => Real.log (Z k) / n k) atTop (𝓝 (-Real.log (1 - z)))) →
    (Tendsto (fun k => Real.log (J k) / n k) atTop
      (𝓝 (γ * Real.log Q - Real.log (1 - 1 / Q)))) →
    Tendsto (fun k => Real.log (Q - 1) / n k + (m k / n k - 2) * Real.log Q +
      (m k / n k) * θ + (Real.log (Z k) / n k - Real.log (J k) / n k) +
      (Real.log (1 - z) - Real.log (1 - 1 / Q)))
      atTop (𝓝 ((a - 2 - γ) * Real.log Q + a * θ)) := by
  dsimp only
  intro hz hJ
  have hconstant : Tendsto (fun k => Real.log (Q - 1) / n k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hpow : Tendsto (fun k => (m k / n k - 2) * Real.log Q) atTop
      (𝓝 ((a - 2) * Real.log Q)) :=
    (hm.sub tendsto_const_nhds).mul tendsto_const_nhds
  have h := (((hconstant.add hpow).add (hm.mul_const θ)).add (hz.sub hJ)).add
    (tendsto_const_nhds (x := Real.log (1 - Real.exp (-θ) / Q) - Real.log (1 - 1 / Q)))
  convert h using 2 <;> ring

/-- Exact logarithmic form of the prefactor and its positivity on the
domain where the zeta evaluation is taken. -/
theorem pairRatioPrefactor_log {Q θ Z J : ℝ} (hQ : 1 < Q) (hθ : 0 < θ)
    (hZ : 0 < Z) (hJ : 0 < J) {n m : ℕ} (hn : 0 < n) :
    let z := Real.exp (-θ) / Q
    0 < pairRatioPrefactor Q θ Z J n m ∧
      Real.log (pairRatioPrefactor Q θ Z J n m) / (n : ℝ) =
        Real.log (Q - 1) / n + ((m : ℝ) / n - 2) * Real.log Q +
          ((m : ℝ) / n) * θ + (Real.log Z / n - Real.log J / n) +
          (Real.log (1 - z) - Real.log (1 - 1 / Q)) := by
  dsimp only
  let z := Real.exp (-θ) / Q
  let A := 1 - z
  let B := 1 - 1 / Q
  let U := (Q - 1) / J
  let V := Q ^ m / Q ^ (2 * n)
  let E := Real.exp ((m : ℝ) * θ)
  let P := (A / B) ^ n
  have hQ₀ := zero_lt_one.trans hQ
  have hA : 0 < A := sub_pos.mpr ((div_lt_one hQ₀).mpr ((Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos hθ)).trans hQ))
  have hB : 0 < B := sub_pos.mpr ((div_lt_one hQ₀).mpr hQ)
  have hUp : 0 < U := div_pos (sub_pos.mpr hQ) hJ
  have hVp : 0 < V := div_pos (pow_pos hQ₀ _) (pow_pos hQ₀ _)
  have hEp : 0 < E := Real.exp_pos _
  have hPp : 0 < P := pow_pos (div_pos hA hB) _
  have hUZ : 0 < U * Z := mul_pos hUp hZ
  have hUZV : 0 < U * Z * V := mul_pos hUZ hVp
  have hUZVE : 0 < U * Z * V * E := mul_pos hUZV hEp
  refine ⟨mul_pos hUZVE hPp, ?_⟩
  change Real.log (U * Z * V * E * P) / (n : ℝ) = _
  rw [Real.log_mul hUZVE.ne' hPp.ne', Real.log_mul hUZV.ne' hEp.ne',
    Real.log_mul hUZ.ne' hVp.ne', Real.log_mul hUp.ne' hZ.ne']
  have hlogU : Real.log U = Real.log (Q - 1) - Real.log J :=
    Real.log_div (sub_pos.mpr hQ).ne' hJ.ne'
  have hlogV : Real.log V = ((m : ℝ) - 2 * n) * Real.log Q := by
    change Real.log (Q ^ m / Q ^ (2 * n)) = _
    rw [Real.log_div (pow_ne_zero _ hQ₀.ne') (pow_ne_zero _ hQ₀.ne'),
      Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hlogP : Real.log P = (n : ℝ) * (Real.log A - Real.log B) := by
    change Real.log ((A / B) ^ n) = _
    rw [Real.log_pow, Real.log_div hA.ne' hB.ne']
  rw [hlogU, hlogV, hlogP, show Real.log E = (m : ℝ) * θ from Real.log_exp _]
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  change (_ + (n : ℝ) * (Real.log A - Real.log B)) / (n : ℝ) =
    _ + (Real.log A - Real.log B)
  field_simp [hn']
  <;> ring

/-- Riemann–Roch dimension and uniform jet sampling give the normalized
log-inclusion probability used in the size exponent of Lemma 2. -/
theorem logJetInclusion_tendsto {Q a γ : ℝ} (hQ : 0 < Q) (n m g : ℕ → ℕ)
    (hn : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hng : ∀ k, 0 < n k) (hmg : ∀ k, g k ≤ m k)
    (hm : Tendsto (fun k => (m k : ℝ) / n k) atTop (𝓝 a))
    (hg : Tendsto (fun k => (g k : ℝ) / n k) atTop (𝓝 γ)) :
    Tendsto (fun k => Real.log (Q ^ (m k - g k + 1) / Q ^ (2 * n k)) / (n k : ℝ))
      atTop (𝓝 ((a - γ - 2) * Real.log Q)) := by
  have hone : Tendsto (fun k => (1 : ℝ) / n k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have ht : Tendsto (fun k => ((m k : ℝ) / n k - (g k : ℝ) / n k + 1 / n k - 2) *
      Real.log Q) atTop (𝓝 ((a - γ - 2) * Real.log Q)) := by
    simpa only [add_zero] using
      ((((hm.sub hg).add hone).sub (tendsto_const_nhds (x := (2 : ℝ)))).mul_const (Real.log Q))
  apply ht.congr
  intro k
  have hk : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hng k)).ne'
  rw [Real.log_div (pow_ne_zero _ hQ.ne') (pow_ne_zero _ hQ.ne'), Real.log_pow, Real.log_pow,
    Nat.cast_add, Nat.cast_sub (hmg k), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hk]
  <;> ring

private theorem tailWeight_lower {Q θ : ℝ} (hQ : 1 < Q) (hθ : 0 ≤ θ) :
    Real.exp (-θ / (Q - 1)) ≤ (1 - 1 / Q) / (1 - Real.exp (-θ) / Q) := by
  have hQ₀ : 0 < Q := by linarith
  have hQ₁ : 0 < Q - 1 := sub_pos.mpr hQ
  have hx : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)
  have hden : 0 < Q - Real.exp (-θ) := sub_pos.mpr (hx.trans_lt hQ)
  have hratio : 0 < (Q - Real.exp (-θ)) / (Q - 1) := div_pos hden hQ₁
  have hlog := Real.log_le_sub_one_of_pos hratio
  have hdiff : (Q - Real.exp (-θ)) / (Q - 1) - 1 =
      (1 - Real.exp (-θ)) / (Q - 1) := by
    field_simp
    <;> ring
  rw [hdiff] at hlog
  have hbound : 1 - Real.exp (-θ) ≤ θ := by linarith [Real.add_one_le_exp (-θ)]
  have he := (Real.log_le_iff_le_exp hratio).mp
    (hlog.trans (div_le_div_of_nonneg_right hbound hQ₁.le))
  have h := (inv_le_inv₀ (Real.exp_pos (θ / (Q - 1))) hratio).mpr he
  rw [← Real.exp_neg, ← neg_div, inv_div] at h
  rw [one_sub_div hQ₀.ne', one_sub_div hQ₀.ne', div_div_div_cancel_right₀ hQ₀.ne']
  exact h

/-- A Laplace lower bound for every order, obtained by the scalar tail
bound and Jensen's inequality for the finite prefix law. The exponent is
the same mean that appears in the threshold margin. -/
theorem pairTilt_expectation_lower {ι : Type*} [Fintype ι] {Q θ : ℝ}
    (hQ : 1 < Q) (hθ : 0 ≤ θ) (r : ℕ) (v : ι → ℕ)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1) :
    let E := ∑ i, p i * ((v i : ℝ) + if v i = r then 1 / (Q - 1) else 0)
    Real.exp (E * (-θ)) ≤ ∑ i, p i * pairTilt Q θ r (v i) := by
  dsimp only
  let X (i : ι) := ((v i : ℝ) + if v i = r then 1 / (Q - 1) else 0) * (-θ)
  have hj := convexOn_exp.map_sum_le (t := (univ : Finset ι)) (p := X)
    (w := p) (fun i _ => hp i) hmass (fun i _ => Set.mem_univ (X i))
  have hsum :
      (∑ i, p i * X i) = (∑ i, p i * ((v i : ℝ) + if v i = r then 1 / (Q - 1) else 0)) * (-θ) := by
    dsimp only [X]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  simp only [smul_eq_mul, hsum] at hj
  refine hj.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i))
  by_cases hi : v i = r
  · simp only [X, pairTilt, if_pos hi, pow_one, add_mul, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [one_div, inv_mul_eq_div]
    exact tailWeight_lower hQ hθ
  · simp [X, pairTilt, hi]

/-- When the threshold drift is strictly positive, every positive tilt
has positive phase even at zero target gain. -/
theorem pairTilt_phase_positive {ι : Type*} [Fintype ι] {Q θ a : ℝ}
    (hQ : 1 < Q) (hθ : 0 < θ) (r : ℕ) (v : ι → ℕ)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1)
    (hE : (∑ i, p i * ((v i : ℝ) + if v i = r then 1 / (Q - 1) else 0)) < a) :
    0 < a * θ + Real.log (∑ i, p i * pairTilt Q θ r (v i)) := by
  have h := pairTilt_expectation_lower hQ hθ.le r v p hp hmass
  dsimp only at h
  have hl := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hl
  have hg := mul_pos (sub_pos.mpr hE) hθ
  linarith

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
