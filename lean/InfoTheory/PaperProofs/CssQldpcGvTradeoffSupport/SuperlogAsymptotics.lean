import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Theorem 5, Corollary 3 and Theorem 6 as printed

* `thm_css_superlog` (Theorem 5): the finite bound, the `limsup`/`liminf` statements for every
  sequence of codes with `n → ∞` and `d / log n → ∞`, the limit `k / n → 0` for `w ≤ 4`, and the
  logarithmic distance bound above the ceiling.
* `cor_gv_weight_6` (Corollary 3): `w ≥ 5` and `2 h₂(δ) + ε ≥ 6 (w - 1) / (w² + 2)` for every
  admissible weight, for `d ≥ δ n` or `d / log n → ∞`, and the `(6 - o(1)) / (2 h₂(δ) + ε)` bound.
* `thm_stab_superlog` (Theorem 6): the same three parts for general stabilizer codes, given by any
  generators of weight at most `w` (`ExistsStabilizerCode`; the generators may be dependent).

CSS codes enter through `RowWeightCodes.ExistsRowWeightCSSCode`, which bounds the row weights only.
The rates `k / n` lie in `[0, 1]`, so the real-valued `limsup` and `liminf` are the usual ones; the
statements `css_superlog_eventually` and `stab_superlog_eventually` say the same without them.
-/

open Filter Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses

open InfoTheory InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RowWeightCodes
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion

/-! ### From a finite bound to its asymptotic form -/

/-- If the finite bound with error `C / T` holds above the threshold `8 (w+1)^(4T) ln(2n)`, then the
rate of a sequence with `n → ∞` and `d / log n → ∞` is eventually below every `c' > c`. -/
private theorem eventually_lt_of_finite {w : ℕ} {c C : ℝ}
    (n k : ℕ → ℕ) (d : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun i => d i / Real.log (n i : ℝ)) atTop atTop)
    (hfin : ∀ i T : ℕ, 1 ≤ n i → 1 ≤ T →
      8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n i : ℝ)) ≤ d i →
      (k i : ℝ) / (n i : ℝ) < c + C / (T : ℝ))
    {c' : ℝ} (hc : c < c') : ∀ᶠ i in atTop, (k i : ℝ) / (n i : ℝ) < c' := by
  have hgap : 0 < c' - c := sub_pos.mpr hc
  obtain ⟨T, hT⟩ := exists_nat_gt (max 1 (C / (c' - c)))
  have hT1 : 1 ≤ T := by exact_mod_cast ((le_max_left _ _).trans hT.le)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCT : C / (T : ℝ) < c' - c := by
    have h := (le_max_right _ _).trans_lt hT
    rw [div_lt_iff₀ hgap] at h
    rw [div_lt_iff₀ hTpos]
    linarith
  filter_upwards [hn.eventually (eventually_ge_atTop 2),
    hd.eventually (eventually_ge_atTop (16 * ((w + 1 : ℕ) : ℝ) ^ (4 * T)))] with i hi1 hi2
  have hn2 : (2 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hi1
  have hlog : 0 < Real.log (n i : ℝ) := Real.log_pos (by linarith)
  have hlog2 : Real.log (2 * (n i : ℝ)) ≤ 2 * Real.log (n i : ℝ) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num) hn2]
  have hthr : 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n i : ℝ)) ≤ d i := by
    have h1 := (le_div_iff₀ hlog).mp hi2
    have hp : (0 : ℝ) ≤ 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hlog2 hp
    linarith
  linarith [hfin i T (by omega) hT1 hthr]

private theorem limsup_liminf_of_eventually {c : ℝ} (n k : ℕ → ℕ)
    (hkn : ∀ i, k i ≤ n i)
    (h : ∀ c' : ℝ, c < c' → ∀ᶠ i in atTop, (k i : ℝ) / (n i : ℝ) < c') :
    limsup (fun i => (k i : ℝ) / (n i : ℝ)) atTop ≤ c ∧
      1 - c ≤ liminf (fun i => 1 - (k i : ℝ) / (n i : ℝ)) atTop := by
  have h0 : ∀ i, (0 : ℝ) ≤ (k i : ℝ) / (n i : ℝ) := fun i => by positivity
  have _h1 : ∀ i, (k i : ℝ) / (n i : ℝ) ≤ 1 := fun i =>
    div_le_one_of_le₀ (by exact_mod_cast hkn i) (Nat.cast_nonneg _)
  constructor
  · refine le_of_forall_pos_le_add fun η hη => ?_
    exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop h0)
      ((h (c + η) (by linarith)).mono fun _ hi => hi.le)
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have := le_liminf_of_le (f := atTop) (u := fun i => 1 - (k i : ℝ) / (n i : ℝ))
      (a := 1 - c - η)
      (isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fun i => by linarith [h0 i])
      ((h (c + η) (by linarith)).mono fun _ hi => by linarith)
    linarith

private theorem const_mul_log_isBigO (A : ℝ) :
    (fun n : ℕ => A * Real.log (2 * (n : ℝ))) =O[atTop] fun n : ℕ => Real.log (n : ℝ) := by
  refine IsBigO.of_bound (|A| * 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlog' : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hle : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num) hn2]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hlog, Real.norm_of_nonneg hlog', mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg A)

private theorem ceil_error_le {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    1 ≤ ⌈C / η⌉₊ ∧ C / (⌈C / η⌉₊ : ℝ) ≤ η := by
  have hpos : 0 < C / η := div_pos hC hη
  have h1 : 1 ≤ ⌈C / η⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  refine ⟨h1, ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr h1)]
  have := (div_le_iff₀ hη).mp (Nat.le_ceil (C / η))
  linarith

/-! ### Theorem 5 -/

private theorem css_finite {n k d w T : ℕ} (hn : 1 ≤ n) (hw : 4 ≤ w) (hT : 1 ≤ T)
    (hcode : ExistsRowWeightCSSCode n k d w)
    (hd : 8 * ((w : ℝ) + 1) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ (d : ℝ)) :
    (k : ℝ) / (n : ℝ) < ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) + 8 / (T : ℝ) := by
  have h := css_superlog_finite hn hw hT hcode (by push_cast; exact hd)
  rwa [Nat.cast_sub (by omega : 4 ≤ w), Nat.cast_sub (by omega : 2 ≤ w)] at h

/-- Theorem 5, part 1, without `limsup`: the rate is eventually below every number above the
ceiling. -/
theorem css_superlog_eventually {w : ℕ} (hw : 4 ≤ w) (n k d : ℕ → ℕ)
    (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop)
    (hcode : ∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w) {c : ℝ}
    (hc : ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) < c) :
    ∀ᶠ i in atTop, (k i : ℝ) / (n i : ℝ) < c :=
  eventually_lt_of_finite n k (fun i => (d i : ℝ)) hn hd
    (fun i _ hi hT hthr => css_finite hi hw hT (hcode i) (by push_cast at hthr; exact hthr)) hc

/-- **Theorem 5 (`thm:css-superlog`), full statement.** Let `w ≥ 4`. Codes are binary CSS codes whose
*rows* have weight at most `w`; column weights are not restricted.
1. Finite bound, for every `T ≥ 1`.
2. For every sequence with `n → ∞` and `d / log n → ∞`: the `limsup` of the rate and the `liminf` of
   the redundancy.
3. If moreover the check weight is at most `4`, the rate tends to `0`.
4. Rate at least `η` above the ceiling forces `d < 8 (w+1)^(4⌈8/η⌉) ln(2n)`, which is `O(log n)`. -/
theorem thm_css_superlog {w : ℕ} (hw : 4 ≤ w) :
    (∀ n k d T : ℕ, 1 ≤ n → 1 ≤ T → ExistsRowWeightCSSCode n k d w →
      8 * ((w : ℝ) + 1) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ (d : ℝ) →
      (k : ℝ) / (n : ℝ) ≤ ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) + 8 / (T : ℝ)) ∧
    (∀ n k d : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      (∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w) →
      limsup (fun i => (k i : ℝ) / (n i : ℝ)) atTop ≤
          ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) ∧
        6 * ((w : ℝ) - 1) / ((w : ℝ) ^ 2 + 2) ≤
          liminf (fun i => 1 - (k i : ℝ) / (n i : ℝ)) atTop) ∧
    (∀ w' : ℕ, w' ≤ 4 → ∀ n k d : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      (∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w') →
      Tendsto (fun i => (k i : ℝ) / (n i : ℝ)) atTop (𝓝 0)) ∧
    (∀ η : ℝ, 0 < η →
      (∀ n k d : ℕ, 1 ≤ n → ExistsRowWeightCSSCode n k d w →
        ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) + η ≤ (k : ℝ) / (n : ℝ) →
        (d : ℝ) < 8 * ((w : ℝ) + 1) ^ (4 * ⌈8 / η⌉₊) * Real.log (2 * (n : ℝ))) ∧
      (fun n : ℕ => 8 * ((w : ℝ) + 1) ^ (4 * ⌈8 / η⌉₊) * Real.log (2 * (n : ℝ)))
        =O[atTop] fun n : ℕ => Real.log (n : ℝ)) := by
  refine ⟨fun n k d T hn hT hcode hd => (css_finite hn hw hT hcode hd).le, ?_, ?_, ?_⟩
  · intro n k d hn hd hcode
    have h := limsup_liminf_of_eventually n k (fun i => (hcode i).dim_le)
      (fun c' hc => css_superlog_eventually hw n k d hn hd hcode hc)
    refine ⟨h.1, ?_⟩
    have hid : 1 - ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) =
        6 * ((w : ℝ) - 1) / ((w : ℝ) ^ 2 + 2) := by
      have : (w : ℝ) ^ 2 + 2 ≠ 0 := by positivity
      field_simp; ring
    rw [← hid]; exact h.2
  · intro w' hw' n k d hn hd hcode
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun i => ?_, fun a ha => ?_⟩
    · exact ha.trans_le (by positivity)
    · exact css_superlog_eventually le_rfl n k d hn hd (fun i => (hcode i).mono_weight hw')
        (by norm_num; exact ha)
  · intro η hη
    refine ⟨fun n k d hn hcode hrate => ?_, const_mul_log_isBigO _⟩
    by_contra! hge
    obtain ⟨hT, herr⟩ := ceil_error_le (by norm_num : (0 : ℝ) < 8) hη
    linarith [css_finite hn hw hT hcode hge]

/-! ### Corollary 3 -/

/-- The constant check weight `w` admits an infinite sequence of binary CSS codes (row weights at
most `w`) with `n → ∞`, rate at least `1 - 2 h₂(δ) - ε`, and either `d ≥ δ n` or
`d / log n → ∞`. -/
def AdmissibleWeight (δ ε : ℝ) (w : ℕ) : Prop :=
  ∃ n k d : ℕ → ℕ, Tendsto n atTop atTop ∧
    (∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w) ∧
    (∀ i, 1 - 2 * binaryEntropy δ - ε ≤ (k i : ℝ) / (n i : ℝ)) ∧
    ((∀ i, δ * (n i : ℝ) ≤ (d i : ℝ)) ∨
      Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop)

/-- Linear distance is superlogarithmic. -/
theorem superlog_of_linear {δ : ℝ} (hδ : 0 < δ) (n d : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ i, δ * (n i : ℝ) ≤ (d i : ℝ)) :
    Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop := by
  have hnR : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hsqrt : Tendsto (fun i => δ / 2 * √(n i : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hnR).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with i hi
  have hn2 : (2 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hi
  have hlog : 0 < Real.log (n i : ℝ) := Real.log_pos (by linarith)
  have hs : 0 < √(n i : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsq : √(n i : ℝ) * √(n i : ℝ) = n i := Real.mul_self_sqrt (by linarith)
  have hle : Real.log (n i : ℝ) ≤ 2 * √(n i : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hs
    have h2 : Real.log (n i : ℝ) = 2 * Real.log (√(n i : ℝ)) := by
      rw [← hsq, Real.log_mul hs.ne' hs.ne', hsq]; ring
    linarith
  rw [le_div_iff₀ hlog]
  calc δ / 2 * √(n i : ℝ) * Real.log (n i : ℝ)
      ≤ δ / 2 * √(n i : ℝ) * (2 * √(n i : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = δ * (√(n i : ℝ) * √(n i : ℝ)) := by ring
    _ = δ * (n i : ℝ) := by rw [hsq]
    _ ≤ (d i : ℝ) := hd i

private theorem gv_weight_core {δ ε : ℝ} {w : ℕ} (hδ : 0 < δ)
    (hpos : 0 < 1 - 2 * binaryEntropy δ - ε) (h : AdmissibleWeight δ ε w) :
    5 ≤ w ∧ 6 * ((w : ℝ) - 1) / ((w : ℝ) ^ 2 + 2) ≤ 2 * binaryEntropy δ + ε := by
  obtain ⟨n, k, d, hn, hcode, hrate, hdist⟩ := h
  have hd : Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop :=
    hdist.elim (superlog_of_linear hδ n d hn) id
  have hceil : ∀ w' : ℕ, 4 ≤ w' → w ≤ w' → 1 - 2 * binaryEntropy δ - ε ≤
      ((w' : ℝ) - 4) * ((w' : ℝ) - 2) / ((w' : ℝ) ^ 2 + 2) := by
    intro w' hw' hww'
    by_contra! hlt
    obtain ⟨i, hi⟩ := (css_superlog_eventually hw' n k d hn hd
      (fun i => (hcode i).mono_weight hww') hlt).exists
    linarith [hrate i]
  have hw5 : 5 ≤ w := by
    by_contra hlt
    have h4 := hceil 4 le_rfl (by omega)
    norm_num at h4
    linarith
  refine ⟨hw5, ?_⟩
  have h1 := hceil w (by omega) le_rfl
  have hid : 1 - ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) =
      6 * ((w : ℝ) - 1) / ((w : ℝ) ^ 2 + 2) := by
    have : (w : ℝ) ^ 2 + 2 ≠ 0 := by positivity
    field_simp; ring
  linarith

/-- **Corollary 3 (`cor:gv-weight-6`), full statement.**
1. Every admissible check weight satisfies `w ≥ 5` and `2 h₂(δ) + ε ≥ 6 (w - 1) / (w² + 2)`.
2. As `2 h₂(δ) + ε → 0`, every admissible check weight satisfies
   `w ≥ (6 - o(1)) / (2 h₂(δ) + ε)`, uniformly in `δ`, `ε` and `w`. -/
theorem cor_gv_weight_6 :
    (∀ (δ ε : ℝ) (w : ℕ), 0 < δ → δ < 1 / 2 → 0 < ε → 0 < 1 - 2 * binaryEntropy δ - ε →
      AdmissibleWeight δ ε w →
      5 ≤ w ∧ 6 * ((w : ℝ) - 1) / ((w : ℝ) ^ 2 + 2) ≤ 2 * binaryEntropy δ + ε) ∧
    (∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (δ ε : ℝ) (w : ℕ), 0 < δ → δ < 1 / 2 → 0 < ε → 0 < 1 - 2 * binaryEntropy δ - ε →
        2 * binaryEntropy δ + ε < ρ → AdmissibleWeight δ ε w →
        (6 - η) / (2 * binaryEntropy δ + ε) ≤ (w : ℝ)) := by
  refine ⟨fun δ ε w hδ _ _ hpos h => gv_weight_core hδ hpos h, fun η hη =>
    ⟨η / 4, by positivity, fun δ ε w hδ _ _ hpos hsmall h => ?_⟩⟩
  obtain ⟨hw5, hx⟩ := gv_weight_core hδ hpos h
  set x := 2 * binaryEntropy δ + ε
  have hw : (5 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw5
  have hden : (0 : ℝ) < (w : ℝ) ^ 2 + 2 := by positivity
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos (by linarith) hden) hx
  rw [div_le_iff₀ hden] at hx
  rw [div_le_iff₀ hxpos]
  -- `w x ≥ 6 - 4 x`
  have hkey : 6 - 4 * x ≤ (w : ℝ) * x := by
    have h1 : 6 * ((w : ℝ) - 1) * ((w : ℝ) + 4) ≤ x * ((w : ℝ) ^ 2 + 2) * ((w : ℝ) + 4) :=
      mul_le_mul_of_nonneg_right hx (by linarith)
    have h2 : 6 * ((w : ℝ) ^ 2 + 2) ≤ 6 * ((w : ℝ) - 1) * ((w : ℝ) + 4) := by nlinarith
    have h3 : 6 * ((w : ℝ) ^ 2 + 2) ≤ x * ((w : ℝ) + 4) * ((w : ℝ) ^ 2 + 2) := by linarith
    have h4 := le_of_mul_le_mul_right h3 hden
    linarith
  linarith

/-! ### Theorem 6 -/

/-- There is a binary stabilizer code on `n` qubits with logical dimension `k`, distance at least
`d`, and check weight at most `w`: the stabilizer is spanned by some commuting generators `G`, not
necessarily independent, each of Pauli weight at most `w`. Column weights are not restricted. -/
def ExistsStabilizerCode (n k : ℕ) (d : ℝ) (w : ℕ) : Prop :=
  ∃ (M : ℕ) (G : Fin M → Pauli n),
    (∀ a b : Fin M, symp (G a) (G b) = 0) ∧
    (∀ a : Fin M, pauliWeight (G a) ≤ w) ∧
    k + Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range G)) = n ∧
    (∀ v : Pauli n, syndrome G v = 0 →
      v ∉ Submodule.span (ZMod 2) (Set.range G) → d ≤ (pauliWeight v : ℝ))

/-- Independent checks can be selected among the generators. -/
theorem existsBinaryStabilizerCode_iff {n k : ℕ} {d : ℝ} {w : ℕ} :
    ExistsBinaryStabilizerCode n k d w ↔ ExistsStabilizerCode n k d w := by
  constructor
  · rintro ⟨r, R, hkr, hli, hcomm, hwt, hdist⟩
    refine ⟨r, R, hcomm, hwt, ?_, hdist⟩
    rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hkr
  · rintro ⟨M, G, hcomm, hwt, hk, hdist⟩
    classical
    obtain ⟨s, hsub, hspan, hli⟩ := exists_linearIndependent (ZMod 2) (Set.range G)
    have hfin : Finite s := (Set.finite_range G).subset hsub
    let _ : Fintype s := Fintype.ofFinite s
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    let R : Fin (Fintype.card s) → Pauli n := fun i => (e i).val
    have hrange : Set.range R = s := by
      ext v; constructor
      · rintro ⟨i, rfl⟩; exact (e i).property
      · intro hv; exact ⟨e.symm ⟨v, hv⟩, by simp [R]⟩
    have hRspan : Submodule.span (ZMod 2) (Set.range R) =
        Submodule.span (ZMod 2) (Set.range G) := by rw [hrange, hspan]
    have hRli : LinearIndependent (ZMod 2) R := hli.comp e e.injective
    have hR : ∀ i, ∃ a, R i = G a := fun i => by
      obtain ⟨a, ha⟩ := hsub (e i).property; exact ⟨a, ha.symm⟩
    refine ⟨Fintype.card s, R, ?_, hRli, ?_, ?_, ?_⟩
    · rw [← hRspan, finrank_span_eq_card hRli, Fintype.card_fin] at hk; exact hk
    · intro a b
      obtain ⟨a', ha⟩ := hR a; obtain ⟨b', hb⟩ := hR b
      rw [ha, hb]; exact hcomm a' b'
    · intro a; obtain ⟨a', ha⟩ := hR a; rw [ha]; exact hwt a'
    · intro v hv hnot
      refine hdist v ?_ (by rwa [← hRspan])
      funext a
      have hmem : G a ∈ Submodule.span (ZMod 2) (Set.range R) := by
        rw [hRspan]; exact Submodule.subset_span (Set.mem_range_self a)
      change symp (G a) v = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨i, rfl⟩; exact congrFun hv i
      · simp [symp]
      · intro u₁ u₂ _ _ h1 h2; rw [symp_add_left, h1, h2, add_zero]
      · intro α u _ hu; rw [symp_smul_left, hu, mul_zero]

private theorem stab_finite {n k w T : ℕ} {d : ℝ} (hn : 1 ≤ n) (hw : 3 ≤ w) (hT : 1 ≤ T)
    (hcode : ExistsStabilizerCode n k d w)
    (hd : 8 * ((w : ℝ) + 1) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ d) :
    (k : ℝ) / (n : ℝ) < ((w : ℝ) - 3) / ((w : ℝ) + 2) + 5 / (T : ℝ) := by
  have h := stab_superlog_finite hn hw hT (existsBinaryStabilizerCode_iff.mpr hcode)
    (by push_cast; exact hd)
  rwa [Nat.cast_sub (by omega : 3 ≤ w)] at h

/-- Theorem 6, asymptotic part, without `limsup`. -/
theorem stab_superlog_eventually {w : ℕ} (hw : 3 ≤ w) (n k : ℕ → ℕ) (d : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun i => d i / Real.log (n i : ℝ)) atTop atTop)
    (hcode : ∀ i, ExistsStabilizerCode (n i) (k i) (d i) w) {c : ℝ}
    (hc : ((w : ℝ) - 3) / ((w : ℝ) + 2) < c) :
    ∀ᶠ i in atTop, (k i : ℝ) / (n i : ℝ) < c :=
  eventually_lt_of_finite n k d hn hd
    (fun i _ hi hT hthr => stab_finite hi hw hT (hcode i) (by push_cast at hthr; exact hthr)) hc

/-- **Theorem 6 (`thm:stab-superlog`), full statement.** Let `w ≥ 3`. Codes are binary stabilizer
codes spanned by generators of Pauli weight at most `w`; column weights are not restricted.
1. Finite bound, for every `T ≥ 1`.
2. For every sequence with `n → ∞` and `d / log n → ∞`: the `limsup` of the rate and the `liminf` of
   the redundancy.
3. Rate at least `η` above the ceiling forces `d < 8 (w+1)^(4⌈5/η⌉) ln(2n)`, which is `O(log n)`. -/
theorem thm_stab_superlog {w : ℕ} (hw : 3 ≤ w) :
    (∀ (n k T : ℕ) (d : ℝ), 1 ≤ n → 1 ≤ T → ExistsStabilizerCode n k d w →
      8 * ((w : ℝ) + 1) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ d →
      (k : ℝ) / (n : ℝ) ≤ ((w : ℝ) - 3) / ((w : ℝ) + 2) + 5 / (T : ℝ)) ∧
    (∀ (n k : ℕ → ℕ) (d : ℕ → ℝ), Tendsto n atTop atTop →
      Tendsto (fun i => d i / Real.log (n i : ℝ)) atTop atTop →
      (∀ i, ExistsStabilizerCode (n i) (k i) (d i) w) →
      limsup (fun i => (k i : ℝ) / (n i : ℝ)) atTop ≤ ((w : ℝ) - 3) / ((w : ℝ) + 2) ∧
        5 / ((w : ℝ) + 2) ≤ liminf (fun i => 1 - (k i : ℝ) / (n i : ℝ)) atTop) ∧
    (∀ η : ℝ, 0 < η →
      (∀ (n k : ℕ) (d : ℝ), 1 ≤ n → ExistsStabilizerCode n k d w →
        ((w : ℝ) - 3) / ((w : ℝ) + 2) + η ≤ (k : ℝ) / (n : ℝ) →
        d < 8 * ((w : ℝ) + 1) ^ (4 * ⌈5 / η⌉₊) * Real.log (2 * (n : ℝ))) ∧
      (fun n : ℕ => 8 * ((w : ℝ) + 1) ^ (4 * ⌈5 / η⌉₊) * Real.log (2 * (n : ℝ)))
        =O[atTop] fun n : ℕ => Real.log (n : ℝ)) := by
  refine ⟨fun n k T d hn hT hcode hd => (stab_finite hn hw hT hcode hd).le, ?_, ?_⟩
  · intro n k d hn hd hcode
    have hkn : ∀ i, k i ≤ n i := fun i => by
      obtain ⟨_, _, _, _, hk, _⟩ := hcode i; omega
    have h := limsup_liminf_of_eventually n k hkn
      (fun c' hc => stab_superlog_eventually hw n k d hn hd hcode hc)
    refine ⟨h.1, ?_⟩
    have hid : 1 - ((w : ℝ) - 3) / ((w : ℝ) + 2) = 5 / ((w : ℝ) + 2) := by
      have : (w : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    rw [← hid]; exact h.2
  · intro η hη
    refine ⟨fun n k d hn hcode hrate => ?_, const_mul_log_isBigO _⟩
    by_contra! hge
    obtain ⟨hT, herr⟩ := ceil_error_le (by norm_num : (0 : ℝ) < 5) hη
    linarith [stab_finite hn hw hT hcode hge]

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses
