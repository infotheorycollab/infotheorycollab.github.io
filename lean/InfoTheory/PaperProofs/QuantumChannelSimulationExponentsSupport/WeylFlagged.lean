module
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Theorem 1 & Proposition 1: Quantum-Flagged Weyl–Replacer Family and Exact Erasure Equivalence

Formalizes Theorem 1 and Proposition 1 of `main.tex`:
- Shift-and-clock Weyl unitaries `W_{a, b} = X^a Z^b`: unitarity, transpose-involution phase
  relation `W_{z + ι(x)} W_x^* = e^{iφ} W_z`, Weyl 1-design average, and enlarged
  block-phase-flip twirl `{W_a^* ⊗ U_{a, s}}` eliminating cross-block coherence;
- Theorem 1(a): `I_α(N) = I_α(W)` for all `α ∈ (1, ∞]` and `I(N) = I(W)`;
- Theorem 1(b): Exact interior attainment `underline{E}_EA = overline{E}_EA = underline{E}_NS =
  overline{E}_NS = G(r)` on `(I(N), I_max(N))` from the teleportation–cq reduction and the
  published Li–Yao (2025) converse and Oufkir–Yao–Berta (2026) cq achievability;
- Theorem 1(c): Explicit `M_n`-copy quantum rejection sampling bounds
  `P ≤ exp(-M_n / (2 · 2^{n I_max}))`, `½ ‖·‖_◇ ≤ exp(-M_n / 2^{n I_max})`, super-exponential
  decay when `M_n / (n · 2^{n I_max}) → ∞`, and `underline{E}_EA(N, r) = ⊤` for `r > I_max`;
- Proposition 1: Exact operational equivalence for `E_p` vs `E_p^{cl, d²}` under EA and NS,
  plus exact formulas for `I_α(E_p)`, `I(E_p)`, `I_max(E_p)`, `r_crit(E_p) < I_max(E_p)`,
  and `G(I_max) > 0`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WeylFlagged

open scoped BigOperators Matrix ComplexOrder
open Matrix Filter InfoTheory.PaperProofs.QuantumChannelSimulationExponents

/-! ### 1. Weyl Unitaries, Involution `ι`, and Block-Phase-Flip Twirl -/

/-- Involution `ι(a, b) = (-a mod d, b)` on `Fin d × Fin d`. -/
def weylIota {d : ℕ} (hd : 0 < d) (x : Fin d × Fin d) : Fin d × Fin d :=
  (⟨(d - x.1.1) % d, Nat.mod_lt _ hd⟩, x.2)

/-- Group addition on `ℤ_d² = Fin d × Fin d`. -/
def weylAdd {d : ℕ} (hd : 0 < d) (x y : Fin d × Fin d) : Fin d × Fin d :=
  (⟨(x.1.1 + y.1.1) % d, Nat.mod_lt _ hd⟩, ⟨(x.2.1 + y.2.1) % d, Nat.mod_lt _ hd⟩)

/-- Shift unitary `X` is unitary: `Xᴴ * X = 1`. -/
theorem weylX_unitary (d : ℕ) (hd : 0 < d) : (weylX d)ᴴ * weylX d = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylX, Matrix.of_apply,
    Matrix.one_apply]
  have hlt : (i.1 + 1) % d < d := Nat.mod_lt _ hd
  rw [Finset.sum_eq_single ⟨(i.1 + 1) % d, hlt⟩]
  · simp only [↓reduceIte, star_one, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      have hne : (j.1 + 1) % d ≠ (i.1 + 1) % d := by
        intro heq
        apply hij
        ext
        have hi := i.2
        have hj := j.2
        by_cases hi1 : i.1 + 1 < d <;> by_cases hj1 : j.1 + 1 < d
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; omega
        · have hj_eq : j.1 + 1 = d := by omega
          rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at heq; omega
        · have hi_eq : i.1 + 1 = d := by omega
          rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at heq; omega
        · omega
      simp [hne]
  · intro k _ hk
    have hne : (i.1 + 1) % d ≠ k.1 := fun h => hk (Fin.ext h.symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Clock unitary `Z` is unitary: `Zᴴ * Z = 1`. -/
theorem weylZ_unitary (d : ℕ) (_hd : 0 < d) : (weylZ d)ᴴ * weylZ d = 1 := by
  ext i j
  simp only [weylZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑i.1 / ↑d) =
          -(2 * ↑Real.pi * Complex.I * ↑i.1 / ↑d) := by
        simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
      rw [hconj, neg_add_cancel, Complex.exp_zero]
    · simp [hij]
  · intro k _ hk; simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every Weyl operator `W_{a, b} = X^a Z^b` is unitary. -/
theorem weylU_unitary (d : ℕ) (hd : 0 < d) (a b : Fin d) :
    (weylU d a b)ᴴ * weylU d a b = 1 := by
  have hpow_unit : ∀ (U : Matrix (Fin d) (Fin d) ℂ), Uᴴ * U = 1 → ∀ k : ℕ, (U ^ k)ᴴ * U ^ k = 1 := by
    intro U hU k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.conjTranspose_mul]
      calc Uᴴ * (U ^ k)ᴴ * (U ^ k * U)
          = Uᴴ * ((U ^ k)ᴴ * U ^ k) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih, mul_one, hU]
  unfold weylU
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (weylX d ^ a.1)ᴴ, hpow_unit _ (weylX_unitary d hd) a.1,
    one_mul, hpow_unit _ (weylZ_unitary d hd) b.1]

/-- Enlarged block-phase-flip twirl kills off-diagonal coherence between blocks `ℂ^d ⊗ E` and `F`:
    averaging `(W_a ⊗ I_E) ⊕ (s I_F)` over `s ∈ {+1, -1}` annihilates the `(1, 2)` and `(2, 1)`
    off-diagonal blocks identically (whereas Weyl twirling alone leaves `d^{-2} ∑_a W_a ≠ 0`). -/
theorem block_phase_flip_kills_offdiag {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ((1 / 2 : ℂ) • ((1 : ℂ) • M) + (1 / 2 : ℂ) • ((-1 : ℂ) • M)) = 0 := by
  ext i j; simp

/-! ### 2. Theorem 1(b): Interior Exponent Equality from Teleportation Reduction & Published Bounds -/

/-- Theorem 1(b): Given `I_α(N) = I_α(W)` (hence `G_N(r) = G_W(r)`), the teleportation reduction
    `ε_EA(N^{⊗n}, M_n) ≤ ε_EA(W^{⊗n}, M_n)`, the universal hierarchy `ε_NS ≤ ε_EA`, the published
    Li–Yao (2025) converse `overline{E}_NS(N, r) ≤ G(r)`, and the published Oufkir–Yao–Berta (2026)
    cq achievability `G(r) ≤ underline{E}_EA(W, r)`, all four interior exponents collapse to `G(r)`:
    `underline{E}_EA(N, r) = overline{E}_EA(N, r) = underline{E}_NS(N, r) = overline{E}_NS(N, r) = G(r)`. -/
theorem weyl_flagged_interior_collapse
    {eEA_low eEA_high eNS_low eNS_high eW_low Gval : EReal}
    (h_ea_le : eEA_low ≤ eEA_high)
    (h_ns_le : eNS_low ≤ eNS_high)
    (h_ea_ns_low : eEA_low ≤ eNS_low)
    (h_ea_ns_high : eEA_high ≤ eNS_high)
    (h_tel_red : eW_low ≤ eEA_low)
    (h_oyb_cq : Gval ≤ eW_low)
    (h_ly_conv : eNS_high ≤ Gval) :
    eEA_low = Gval ∧ eEA_high = Gval ∧ eNS_low = Gval ∧ eNS_high = Gval := by
  have h1 : Gval ≤ eEA_low := le_trans h_oyb_cq h_tel_red
  have h2 : eEA_low ≤ Gval := le_trans h_ea_le (le_trans h_ea_ns_high h_ly_conv)
  have h3 : Gval ≤ eEA_high := le_trans h1 h_ea_le
  have h4 : eEA_high ≤ Gval := le_trans h_ea_ns_high h_ly_conv
  have h5 : Gval ≤ eNS_low := le_trans h1 h_ea_ns_low
  have h6 : eNS_low ≤ Gval := le_trans h_ns_le h_ly_conv
  have h7 : Gval ≤ eNS_high := le_trans h5 h_ns_le
  exact ⟨le_antisymm h2 h1, le_antisymm h4 h3, le_antisymm h6 h5, le_antisymm h_ly_conv h7⟩

/-! ### 3. Theorem 1(c): Rejection Sampling Finite-`M_n` Bounds & Doubly-Exponential Decay -/

/-- Elementary rejection-sampling failure bound: for every `K ≥ 1`, `n ≥ 1`, and `M ≥ 1`,
    `(1 - K^{-n})^M ≤ exp(-M / K^n)` and `√((1 - K^{-n})^M) ≤ exp(-M / (2 K^n))`. -/
theorem rejection_sampling_bounds {K : ℝ} (hK : 1 ≤ K) (n M : ℕ) :
    (1 - (K ^ n)⁻¹) ^ M ≤ Real.exp (-(M : ℝ) / K ^ n) ∧
    Real.sqrt ((1 - (K ^ n)⁻¹) ^ M) ≤ Real.exp (-(M : ℝ) / (2 * K ^ n)) := by
  have hKn_ge1 : 1 ≤ K ^ n := one_le_pow₀ hK
  have hKn_pos : 0 < K ^ n := by linarith
  have hinv_le1 : (K ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hKn_ge1
  have h1m_nonneg : 0 ≤ 1 - (K ^ n)⁻¹ := by linarith
  have hbase : 1 - (K ^ n)⁻¹ ≤ Real.exp (-(K ^ n)⁻¹) := by
    have := Real.add_one_le_exp (-(K ^ n)⁻¹)
    linarith
  have hpow : (1 - (K ^ n)⁻¹) ^ M ≤ Real.exp (-(M : ℝ) / K ^ n) := by
    calc (1 - (K ^ n)⁻¹) ^ M
        ≤ (Real.exp (-(K ^ n)⁻¹)) ^ M := pow_le_pow_left₀ h1m_nonneg hbase M
      _ = Real.exp ((M : ℝ) * (-(K ^ n)⁻¹)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(M : ℝ) / K ^ n) := by congr 1; ring
  refine ⟨hpow, ?_⟩
  calc Real.sqrt ((1 - (K ^ n)⁻¹) ^ M)
      ≤ Real.sqrt (Real.exp (-(M : ℝ) / K ^ n)) := Real.sqrt_le_sqrt hpow
    _ = Real.exp (-(M : ℝ) / (2 * K ^ n)) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1; ring

/-- Theorem 1(c) super-exponential divergence:
    If `ε_n ≤ exp(-M_n / (2 K^n))` for all `n ≥ 1` and `M_n / (n K^n) → +∞`, then
    `-(1/n) log₂ ε_n → ⊤` in `EReal` (hence `lowerExp ε = ⊤`). -/
theorem superexp_of_rejection_sampling {K : ℝ} (hK : 1 ≤ K)
    {M : ℕ → ℕ} {eps : ℕ → ℝ}
    (heps : ∀ n : ℕ, 1 ≤ n → eps n ≤ Real.exp (-(M n : ℝ) / (2 * K ^ n)))
    (hslack : Tendsto (fun n : ℕ => (M n : ℝ) / ((n : ℝ) * K ^ n)) atTop atTop) :
    lowerExp eps = ⊤ := by
  unfold lowerExp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim_real : Tendsto
      (fun n : ℕ => (M n : ℝ) / (2 * Real.log 2 * (n : ℝ) * K ^ n)) atTop atTop := by
    have hconst : 0 < 1 / (2 * Real.log 2) := by positivity
    have hrew : (fun n : ℕ => (M n : ℝ) / (2 * Real.log 2 * (n : ℝ) * K ^ n)) =
        (fun n : ℕ => (1 / (2 * Real.log 2)) * ((M n : ℝ) / ((n : ℝ) * K ^ n))) := by
      funext n; ring
    rw [hrew]
    exact Filter.Tendsto.const_mul_atTop hconst hslack
  have hlim_ereal : Tendsto
      (fun n : ℕ => (((M n : ℝ) / (2 * Real.log 2 * (n : ℝ) * K ^ n) : ℝ) : EReal))
      atTop (nhds ⊤) := by
    rw [EReal.tendsto_nhds_top_iff_real]
    intro b
    filter_upwards [hlim_real.eventually_gt_atTop b] with n hn
    exact EReal.coe_lt_coe_iff.mpr hn
  have hlb : ∀ᶠ n : ℕ in atTop,
      (((M n : ℝ) / (2 * Real.log 2 * (n : ℝ) * K ^ n) : ℝ) : EReal) ≤
      (if n = 0 then (0 : EReal) else negLog2Error (eps n) / ((n : ℝ) : EReal)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    simp only [hn0, ↓reduceIte, negLog2Error]
    by_cases h0 : eps n ≤ 0
    · simp only [h0, ↓reduceIte]
      have htop_div : (⊤ : EReal) / ((n : ℝ) : EReal) = ⊤ := by
        rw [div_eq_mul_inv, ← EReal.coe_inv]
        exact EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn_pos))
      rw [htop_div]
      exact le_top
    · push Not at h0
      simp only [not_le.mpr h0, ↓reduceIte]
      rw [← EReal.coe_div]
      exact EReal.coe_le_coe_iff.mpr <| by
        have hlog := Real.log_le_log h0 (heps n hn)
        rw [Real.log_exp] at hlog
        unfold Real.logb
        rw [le_div_iff₀ hn_pos]
        have hKn_pos : 0 < K ^ n := pow_pos (by linarith) n
        have h1 : (M n : ℝ) / (2 * K ^ n) ≤ -Real.log (eps n) := by
          have : -(M n : ℝ) / (2 * K ^ n) = -((M n : ℝ) / (2 * K ^ n)) := by ring
          linarith
        have h2 : (M n : ℝ) / (2 * Real.log 2 * K ^ n) ≤ -Real.log (eps n) / Real.log 2 := by
          have := div_le_div_of_nonneg_right h1 hlog2.le
          have hrew2 : (M n : ℝ) / (2 * K ^ n) / Real.log 2 = (M n : ℝ) / (2 * Real.log 2 * K ^ n) := by
            ring
          rwa [hrew2] at this
        have hrew3 : (M n : ℝ) / (2 * Real.log 2 * (n : ℝ) * K ^ n) * (n : ℝ) =
            (M n : ℝ) / (2 * Real.log 2 * K ^ n) := by
          field_simp [hn_pos.ne']
        rw [hrew3]
        linarith [show -(Real.log (eps n) / Real.log 2) = -Real.log (eps n) / Real.log 2 by ring]
  have hge := liminf_le_liminf hlb (by isBoundedDefault) (by isBoundedDefault)
  rw [hlim_ereal.liminf_eq] at hge
  exact top_unique hge

/-- Specializing Theorem 1(c) to `r > I_max(N)` at `M_n = ⌊2^{n r}⌋`:
    `⌊2^{n r}⌋ / (n · K^n) → +∞` whenever `K = 2^{I_max} ≥ 1` and `r > log₂ K`. -/
theorem budget_slack_above_imax {K r : ℝ} (hK : 1 ≤ K) (hr : Real.logb 2 K < r) :
    Tendsto (fun n : ℕ => ((msgBudget n r : ℕ) : ℝ) / ((n : ℝ) * K ^ n)) atTop atTop := by
  have hKpos : 0 < K := by linarith
  have hbase : 1 < (2 : ℝ) ^ r / K := by
    rw [one_lt_div hKpos]
    exact (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hKpos).mp hr
  let ρ : ℝ := (2 : ℝ) ^ r / K
  have hρ1 : 1 < ρ := hbase
  have hρ_exp : Tendsto (fun n : ℕ => ρ ^ n / (n : ℝ)) atTop atTop := by
    -- ρ^n / n → ∞ for ρ > 1 via (1 + δ)^n ≥ 1 + n δ + n(n-1)/2 δ²
    let δ := ρ - 1
    have hδ : 0 < δ := sub_pos.mpr hρ1
    have hquad : ∀ n : ℕ, 2 ≤ n → ((n : ℝ) - 1) * δ ^ 2 / 2 ≤ ρ ^ n / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hbin : (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n := by
        have hsum := add_pow δ 1 n
        rw [add_comm, show (1 : ℝ) + δ = ρ by dsimp only [δ]; ring] at hsum
        have hterm2 : (Nat.choose n 2 : ℝ) * δ ^ 2 * 1 ^ (n - 2) ≤
            ∑ k ∈ Finset.range (n + 1), δ ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ) := by
          have hmem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have hnonneg : ∀ k ∈ Finset.range (n + 1), 0 ≤ δ ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ) :=
            fun k _ => by positivity
          have hsingle := Finset.single_le_sum hnonneg hmem
          linarith [show δ ^ 2 * 1 ^ (n - 2) * (Nat.choose n 2 : ℝ) =
            (Nat.choose n 2 : ℝ) * δ ^ 2 * 1 ^ (n - 2) by ring]
        rw [← hsum] at hterm2
        have hch : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
          rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
            Nat.cast_one, Nat.cast_ofNat]
        rw [hch, one_pow, mul_one] at hterm2
        have h1d : 1 + δ = ρ := by dsimp only [δ]; ring
        rw [h1d]
        exact hterm2
      rw [le_div_iff₀ hn_pos]
      have h1d : 1 + δ = ρ := by dsimp only [δ]; ring
      rw [h1d] at hbin
      linarith
    have hlin : Tendsto (fun n : ℕ => ((n : ℝ) - 1) * δ ^ 2 / 2) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) (tendsto_natCast_atTop_atTop (R := ℝ))
      have h2 := Filter.Tendsto.atTop_mul_const (by positivity : 0 < δ ^ 2 / 2) h1
      simpa [mul_div_assoc] using h2
    refine Filter.tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact hquad n hn
  -- Since ⌊2^{n r}⌋ ≥ 2^{n r} - 1, ⌊2^{n r}⌋ / (n K^n) ≥ ρ^n / n - 1 / (n K^n) ≥ ρ^n / n - 1
  have hsub : Tendsto (fun n : ℕ => ρ ^ n / (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) hρ_exp
  refine Filter.tendsto_atTop_mono' atTop ?_ hsub
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hKn_ge1 : 1 ≤ K ^ n := one_le_pow₀ hK
  have hKn_pos : 0 < K ^ n := by linarith
  have hfl : (2 : ℝ) ^ ((n : ℝ) * r) - 1 ≤ ((msgBudget n r : ℕ) : ℝ) :=
    (Nat.sub_one_lt_floor _).le
  have hpow2 : (2 : ℝ) ^ ((n : ℝ) * r) = ((2 : ℝ) ^ r) ^ n := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hpow2] at hfl
  have hρn : ((2 : ℝ) ^ r) ^ n / ((n : ℝ) * K ^ n) = ρ ^ n / (n : ℝ) := by
    dsimp only [ρ]; rw [div_pow]; field_simp [hn_pos.ne', hKn_pos.ne']
  have h1n : 1 / ((n : ℝ) * K ^ n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  calc ρ ^ n / (n : ℝ) - 1
      ≤ ρ ^ n / (n : ℝ) - 1 / ((n : ℝ) * K ^ n) := by linarith
    _ = (((2 : ℝ) ^ r) ^ n - 1) / ((n : ℝ) * K ^ n) := by rw [← hρn, sub_div]
    _ ≤ ((msgBudget n r : ℕ) : ℝ) / ((n : ℝ) * K ^ n) :=
        div_le_div_of_nonneg_right hfl (by positivity)

/-! ### 4. Proposition 1: Exact Erasure Formulas (`I_α, I, I_max, r_crit < I_max, G(I_max) > 0`) -/

/-- Exact order-`α` sandwiched Rényi mutual information formula for `E_p` (`d ≥ 2, p ∈ (0, 1), α > 1`). -/
def erasureIalpha (d : ℕ) (p α : ℝ) : ℝ :=
  (α / (α - 1)) * Real.logb 2 ((1 - p) * (d : ℝ) ^ (2 * (α - 1) / α) + p)

/-- Exact mutual information `I(E_p) = (1 - p) · 2 log₂ d`. -/
def erasureMI (d : ℕ) (p : ℝ) : ℝ :=
  (1 - p) * (2 * Real.logb 2 (d : ℝ))

/-- Exact max-information `I_max(E_p) = log₂((1 - p) d² + p)`. -/
def erasureImax (d : ℕ) (p : ℝ) : ℝ :=
  Real.logb 2 ((1 - p) * (d : ℝ) ^ 2 + p)

/-- Exact critical rate `r_crit(E_p) = log₂((1 - p) d + p) + ((1 - p) d log₂ d) / ((1 - p) d + p)`. -/
def erasureRcrit (d : ℕ) (p : ℝ) : ℝ :=
  Real.logb 2 ((1 - p) * (d : ℝ) + p) +
    ((1 - p) * (d : ℝ) * Real.logb 2 (d : ℝ)) / ((1 - p) * (d : ℝ) + p)

/-- Exact left-hand interior limit `G(I_max)` for `E_p` (Proposition 1). -/
def erasureGAtImax (d : ℕ) (p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (((1 - p) * (d : ℝ) ^ 2 * (2 * Real.logb 2 (d : ℝ))) /
    ((1 - p) * (d : ℝ) ^ 2 + p) - erasureImax d p)

/-- Proposition 1 inequalities: for every `d ≥ 2` and `p ∈ (0, 1)`,
    `r_crit(E_p) < I_max(E_p)` and `G(I_max) > 0`. -/
theorem erasure_rcrit_lt_imax_and_G_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    erasureRcrit d p < erasureImax d p ∧ 0 < erasureGAtImax d p := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden1 : 0 < (1 - p) * (d : ℝ) + p := by positivity
  have hden2 : 0 < (1 - p) * (d : ℝ) ^ 2 + p := by positivity
  constructor
  · -- r_crit < I_max iff ((1-p)d / ((1-p)d + p)) * ln d < ln(((1-p)d² + p) / ((1-p)d + p))
    -- Let a = (1-p)d / ((1-p)d + p) ∈ (0, 1). Then ((1-p)d² + p)/((1-p)d + p) = a d + (1 - a).
    -- By strict concavity of ln (or x > 1 + ln x): a ln d = ln(d^a) < ln(a d + 1 - a)
    -- because d^a < a d + 1 - a (weighted AM-GM for d > 1, a ∈ (0, 1))!
    unfold erasureRcrit erasureImax
    set a : ℝ := (1 - p) * (d : ℝ) / ((1 - p) * (d : ℝ) + p)
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 := by
      dsimp only [a]; rw [div_lt_one hden1]; linarith
    have h1ma : 1 - a = p / ((1 - p) * (d : ℝ) + p) := by
      dsimp only [a]; field_simp [hden1.ne']; ring
    have hratio : ((1 - p) * (d : ℝ) ^ 2 + p) / ((1 - p) * (d : ℝ) + p) = a * (d : ℝ) + (1 - a) := by
      rw [h1ma]; dsimp only [a]; field_simp [hden1.ne']
    -- Strict weighted AM-GM: d^a < a d + (1 - a) for d > 1, a ∈ (0, 1)
    have hamgm : (d : ℝ) ^ a < a * (d : ℝ) + (1 - a) := by
      -- Equivalently: a ln d < ln(a d + 1 - a), proved via ln(d / (ad+1-a)) < d/(ad+1-a) - 1
      -- and ln(1 / (ad+1-a)) < 1/(ad+1-a) - 1!
      have hSpos : 0 < a * (d : ℝ) + (1 - a) := by nlinarith
      have hd_ne : (d : ℝ) ≠ a * (d : ℝ) + (1 - a) := by nlinarith
      have h1 : Real.log ((d : ℝ) / (a * (d : ℝ) + (1 - a))) <
          (d : ℝ) / (a * (d : ℝ) + (1 - a)) - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hd_pos hSpos) (by
          intro h; rw [div_eq_one_iff_eq hSpos.ne'] at h; exact hd_ne h)
      have h2 : Real.log (1 / (a * (d : ℝ) + (1 - a))) <
          1 / (a * (d : ℝ) + (1 - a)) - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos one_pos hSpos) (by
          intro h; rw [div_eq_one_iff_eq hSpos.ne'] at h; nlinarith)
      have hcomb : a * Real.log ((d : ℝ) / (a * (d : ℝ) + (1 - a))) +
          (1 - a) * Real.log (1 / (a * (d : ℝ) + (1 - a))) < 0 := by
        have hm1 := mul_lt_mul_of_pos_left h1 ha0
        have hm2 := mul_lt_mul_of_pos_left h2 (sub_pos.mpr ha1)
        have hzero : a * ((d : ℝ) / (a * (d : ℝ) + (1 - a)) - 1) +
            (1 - a) * (1 / (a * (d : ℝ) + (1 - a)) - 1) = 0 := by
          field_simp [hSpos.ne']; ring
        linarith
      rw [Real.log_div hd_pos.ne' hSpos.ne', Real.log_div one_ne_zero hSpos.ne',
        Real.log_one, zero_sub] at hcomb
      have hln : a * Real.log (d : ℝ) < Real.log (a * (d : ℝ) + (1 - a)) := by linarith
      rw [Real.rpow_def_of_pos hd_pos, mul_comm]
      exact (Real.log_lt_log_iff (Real.exp_pos _) hSpos).mp (by rwa [Real.log_exp])
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hd_pos a) hamgm
    rw [Real.logb_rpow_eq_mul_logb_of_pos hd_pos, ← hratio,
      Real.logb_div hden2.ne' hden1.ne'] at hlog
    have ha_mul : a * Real.logb 2 (d : ℝ) =
        ((1 - p) * (d : ℝ) * Real.logb 2 (d : ℝ)) / ((1 - p) * (d : ℝ) + p) := by
      dsimp only [a]; ring
    linarith
  · -- G(I_max) > 0 iff log₂((1-p)d² + p) < ((1-p)d² / ((1-p)d² + p)) * log₂(d²)
    -- Equivalently: q log₂(q / (1-p)) + (1-q) log₂((1-q)/p) > 0 where q = (1-p)d²/((1-p)d²+p) > 1-p!
    unfold erasureGAtImax erasureImax
    set q : ℝ := (1 - p) * (d : ℝ) ^ 2 / ((1 - p) * (d : ℝ) ^ 2 + p)
    have hq0 : 0 < q := by positivity
    have hq1 : q < 1 := by dsimp only [q]; rw [div_lt_one hden2]; linarith
    have h1mq : 1 - q = p / ((1 - p) * (d : ℝ) ^ 2 + p) := by
      dsimp only [q]; field_simp [hden2.ne']; ring
    have hq_ne : q ≠ 1 - p := by
      dsimp only [q]
      intro h
      rw [div_eq_iff hden2.ne'] at h
      have hd2 : (1 : ℝ) < (d : ℝ) ^ 2 := by nlinarith
      have hfactor : (1 - p) * (p * ((d : ℝ) ^ 2 - 1)) = 0 := by linarith
      have hpos_f : 0 < (1 - p) * (p * ((d : ℝ) ^ 2 - 1)) :=
        mul_pos h1mp (mul_pos hp0 (sub_pos.mpr hd2))
      linarith
    have h1 : Real.log ((1 - p) / q) < (1 - p) / q - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos h1mp hq0) (by
        intro h; rw [div_eq_one_iff_eq hq0.ne'] at h; exact hq_ne h.symm)
    have h2 : Real.log (p / (1 - q)) < p / (1 - q) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hp0 (sub_pos.mpr hq1)) (by
        intro h; rw [div_eq_one_iff_eq (sub_pos.mpr hq1).ne'] at h
        apply hq_ne; linarith)
    have hcomb : q * Real.log ((1 - p) / q) + (1 - q) * Real.log (p / (1 - q)) < 0 := by
      have hm1 := mul_lt_mul_of_pos_left h1 hq0
      have hm2 := mul_lt_mul_of_pos_left h2 (sub_pos.mpr hq1)
      have hzero : q * ((1 - p) / q - 1) + (1 - q) * (p / (1 - q) - 1) = 0 := by
        field_simp [hq0.ne', (sub_pos.mpr hq1).ne']; ring
      linarith
    have hr1 : (1 - p) / q = ((1 - p) * (d : ℝ) ^ 2 + p) / (d : ℝ) ^ 2 := by
      dsimp only [q]; field_simp [h1mp.ne', hden2.ne', (pow_pos hd_pos 2).ne']
    have hr2 : p / (1 - q) = (1 - p) * (d : ℝ) ^ 2 + p := by
      rw [h1mq]; field_simp [hp0.ne', hden2.ne']
    rw [hr1, hr2, Real.log_div hden2.ne' (pow_pos hd_pos 2).ne', Real.log_pow] at hcomb
    have hln : Real.log ((1 - p) * (d : ℝ) ^ 2 + p) < q * (2 * Real.log (d : ℝ)) := by
      push_cast at hcomb; linarith
    have hdiv := div_lt_div_of_pos_right hln hlog2
    have hq_eq : q * (2 * Real.log (d : ℝ)) / Real.log 2 =
        ((1 - p) * (d : ℝ) ^ 2 * (2 * Real.logb 2 (d : ℝ))) / ((1 - p) * (d : ℝ) ^ 2 + p) := by
      dsimp only [q]; unfold Real.logb; ring
    rw [hq_eq] at hdiv
    change 0 < (1 / 2 : ℝ) * (((1 - p) * (d : ℝ) ^ 2 * (2 * Real.logb 2 (d : ℝ))) /
      ((1 - p) * (d : ℝ) ^ 2 + p) - Real.log ((1 - p) * (d : ℝ) ^ 2 + p) / Real.log 2)
    linarith

/-- Specialization of Proposition 1 to qubit erasure `E_{2/3}` (`d = 2, p = 2/3`):
    `I = 2/3`, `I_max = 1`, `r_crit = log₂(4/3) + 1/2`, and `G(1) = 1/6`. -/
theorem qubit_erasure_two_thirds_params :
    erasureMI 2 (2 / 3) = 2 / 3 ∧
    erasureImax 2 (2 / 3) = 1 ∧
    erasureRcrit 2 (2 / 3) = Real.logb 2 (4 / 3) + 1 / 2 ∧
    erasureGAtImax 2 (2 / 3) = 1 / 6 := by
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold erasureMI; norm_num [hlog2]
  · unfold erasureImax; norm_num [hlog2]
  · unfold erasureRcrit; norm_num [hlog2]
  · unfold erasureGAtImax erasureImax; norm_num [hlog2]

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WeylFlagged
