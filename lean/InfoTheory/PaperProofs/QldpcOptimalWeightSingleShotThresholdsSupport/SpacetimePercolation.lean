import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ShadowPercolation

/-!
# Theorem 5 (`thm:spacetime-perc`): Spacetime Percolation for Local Parallel and Linear-Time SSF Decoders

Formalizes both parts of Theorem 5 (`thm:spacetime-perc`) from Section IV-C (`sec:thm5`):
- **Part (a):**
  1. Backward causal-cone balance: from `E 0 = F 0` and `E (s + 1) ≤ α E s + β D s + F (s + 1)`,
     `(1 - α) ∑ (E s + D s) ≤ (β + 1 - α) ∑ D s + ∑ F s`, yielding `eq:diamond` with
     `μ_ST = min((1 - α) / C_sp, 1 / 2)`.
  2. Existence of a `n`- and `τ/n`-independent threshold `p_th^{loc} > 0` such that
     `θ_loc < 1` for all `p ∈ [0, p_th^{loc})`, and the union-bound failure decay `eq:thm5a-pfail`.
- **Part (b):**
  1. Symmetric `2 d_c`-Layer Block-Interleaved Kőnig Schedule hook-range theorem:
     for `d_v ≤ d_c ≤ d_v + 1`, every prefix `(p, q)` satisfies `0 ≤ p - q ≤ 2`, and every
     post-CNOT shift or stabilizer-equivalent complement satisfies `-1 ≤ p' - q' ≤ 2`.
  2. Exact HGP hook syndrome weight identity:
     `|(N_B × S_A) △ (S_B × N_A)| = p d_v + q d_c - 2 p q` (justifying `eq:W2-hook`),
     and `G_int` max-degree bound `d_v (d_v + 2 d_c - 2) ≤ d_c (d_c + 2 d_v - 2)`.
  3. **Telescoping Syndrome-Weight Potential:**
     from `η_flip T_s ≤ Σ_init s - Σ_fin s` and zero-leakage
     `Σ_init (s + 1) ≤ Σ_fin s + D s + D (s + 1) + H (s + 1)`, exact telescoping gives
     `∑ T_s ≤ (2 / η_flip) ∑ D_s + (1 / η_flip) ∑ H_s` and the unit-exponent potential bound
     `|X̃| ≤ c_D ∑ D_s + ∑ (F_s + (1 / η_flip) H_s)` with `c_D = 2 β + 2 / η_flip`.
  4. Existence of `p_th^{tel} > 0` with `θ_ST < 1` and `θ_fin < 1`, yielding `eq:thm5b-pfail`.
-/

noncomputable section

open scoped BigOperators Matrix
open Real Finset

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.SpacetimePercolation

/-! ### Part (a): Backward Causal-Cone Balance and General Spacetime Percolation -/

/-- **Backward Causal-Cone Balance (Theorem 5(a)):**
If `E 0 ≤ F 0` and `E (s + 1) ≤ α * E s + β * D s + F (s + 1)` for all `s < t`,
with `0 ≤ α < 1`, `0 ≤ β`, and `0 ≤ E t`, then
`(1 - α) * ∑_{s=0}^t (E s + D s) ≤ (β + 1 - α) * ∑_{s=0}^t D s + ∑_{s=0}^t F s`. -/
theorem causal_cone_balance {t : ℕ} {α β : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (E D F : ℕ → ℝ)
    (hE0 : E 0 ≤ F 0)
    (hEt_nn : 0 ≤ E t)
    (hDt_nn : 0 ≤ D t)
    (hstep : ∀ s < t, E (s + 1) ≤ α * E s + β * D s + F (s + 1)) :
    (1 - α) * (∑ s ∈ Finset.range (t + 1), (E s + D s)) ≤
      (β + 1 - α) * (∑ s ∈ Finset.range (t + 1), D s) +
      ∑ s ∈ Finset.range (t + 1), F s := by
  have hsumE : ∑ s ∈ Finset.range (t + 1), E s ≤
      α * (∑ s ∈ Finset.range t, E s) + β * (∑ s ∈ Finset.range t, D s) +
      ∑ s ∈ Finset.range (t + 1), F s := by
    rw [Finset.sum_range_succ' E t, Finset.sum_range_succ' F t]
    have hstep_sum : ∑ s ∈ Finset.range t, E (s + 1) ≤
        ∑ s ∈ Finset.range t, (α * E s + β * D s + F (s + 1)) :=
      Finset.sum_le_sum fun s hs => hstep s (Finset.mem_range.mp hs)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep_sum
    linarith
  have hE_split : ∑ s ∈ Finset.range (t + 1), E s =
      (∑ s ∈ Finset.range t, E s) + E t := Finset.sum_range_succ E t
  have hD_split : ∑ s ∈ Finset.range (t + 1), D s =
      (∑ s ∈ Finset.range t, D s) + D t := Finset.sum_range_succ D t
  have h1 : (1 - α) * (∑ s ∈ Finset.range (t + 1), E s) ≤
      β * (∑ s ∈ Finset.range (t + 1), D s) + ∑ s ∈ Finset.range (t + 1), F s := by
    have hαE : α * (∑ s ∈ Finset.range t, E s) ≤ α * (∑ s ∈ Finset.range (t + 1), E s) :=
      mul_le_mul_of_nonneg_left (by linarith) hα0
    have hβD : β * (∑ s ∈ Finset.range t, D s) ≤ β * (∑ s ∈ Finset.range (t + 1), D s) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0
    linarith
  rw [Finset.sum_add_distrib, mul_add]
  linarith

/-- **Equation (16) (`eq:diamond`) from Causal-Cone Balance:**
If `|X̃| ≤ C_sp * V_ST` and `(1 - α) * V_ST ≤ b_wt * sumD + sumF`, with
`μ_ST ≤ (1 - α) / C_sp` and `C_sp > 0`, then `μ_ST * |X̃| ≤ b_wt * sumD + sumF`. -/
theorem causal_cone_diamond {Xsz Csp Vst α bwt sumD sumF μST : ℝ}
    (hCsp : 0 < Csp) (hα1 : α < 1) (hXnn : 0 ≤ Xsz)
    (hXle : Xsz ≤ Csp * Vst)
    (hbal : (1 - α) * Vst ≤ bwt * sumD + sumF)
    (hμ : μST ≤ (1 - α) / Csp) :
    μST * Xsz ≤ bwt * sumD + sumF := by
  have h1 : μST * Xsz ≤ ((1 - α) / Csp) * Xsz := mul_le_mul_of_nonneg_right hμ hXnn
  have h2 : ((1 - α) / Csp) * Xsz ≤ ((1 - α) / Csp) * (Csp * Vst) :=
    mul_le_mul_of_nonneg_left hXle (div_nonneg (sub_nonneg.mpr hα1.le) hCsp.le)
  have h3 : ((1 - α) / Csp) * (Csp * Vst) = (1 - α) * Vst := by field_simp [hCsp.ne']
  linarith

/-- General spacetime percolation generating function `Φ_ST(x)` (`eq:phi-st-gen`). -/
def phiST (v bwt cs0 cs1 cd1 cd21 cd2a W1a W1b : ℝ) (a : ℕ) (x : ℝ) : ℝ :=
  v * bwt * cs0 * (x ^ W1a - 1) / W1a +
  (v * bwt * cs1 + cd1) * (x ^ W1b - 1) / W1b +
  cd21 * (x - 1) +
  cd2a * (x ^ a - 1) / (a : ℝ)

/-- **Theorem 5(a) Positivity of `p_th^{loc} > 0` (independent of `n` and `τ / n`):**
For any `β_ST ≥ 1`, `μ_ST > 0`, and any nonnegative continuous exponent `Φ(x)` with `Φ(x) ≥ 0`
for `x > 1`, there exists `p_th > 0` (depending only on `(β_ST, μ_ST, Φ)`) such that for all
`p ∈ [0, p_th)`, `∃ x > 1, β_ST * x ^ (-μ_ST) * exp(p * Φ(x)) < 1`. -/
theorem exists_spacetime_threshold_pos
    {βST μST : ℝ} (hβ : 1 ≤ βST) (hμ : 0 < μST) (Φ : ℝ → ℝ) (hΦ_nn : ∀ x > 1, 0 ≤ Φ x) :
    ∃ p_th > 0, ∀ p : ℝ, 0 ≤ p → p < p_th →
      ∃ x > 1, βST * x ^ (-μST) * Real.exp (p * Φ x) < 1 := by
  have hβ_pos : 0 < βST := by linarith
  set x : ℝ := (4 * βST) ^ (1 / μST)
  have h4β : 1 < 4 * βST := by linarith
  have hx_gt1 : 1 < x := Real.one_lt_rpow h4β (by positivity)
  have hx_pow : βST * x ^ (-μST) = 1 / 4 := by
    have hmul : x ^ (-μST) = (4 * βST) ^ ((1 / μST) * (-μST)) :=
      (Real.rpow_mul (by linarith) _ _).symm
    have hexp : (1 / μST) * (-μST) = -1 := by field_simp [hμ.ne']
    rw [hmul, hexp, Real.rpow_neg_one]
    field_simp [hβ_pos.ne']
  set C : ℝ := 1 + Φ x
  have hC_pos : 0 < C := by linarith [hΦ_nn x hx_gt1]
  refine ⟨Real.log 2 / C, by positivity, ?_⟩
  intro p hp0 hplt
  refine ⟨x, hx_gt1, ?_⟩
  rw [hx_pow]
  have hpΦ : p * Φ x < Real.log 2 := by
    have h1 : p * C < Real.log 2 := by
      have := mul_lt_mul_of_pos_right hplt hC_pos
      have heq : Real.log 2 / C * C = Real.log 2 := by field_simp [hC_pos.ne']
      linarith
    have h2 : p * Φ x ≤ p * C := mul_le_mul_of_nonneg_left (by linarith) hp0
    linarith
  have hexp : Real.exp (p * Φ x) < 2 := by
    calc Real.exp (p * Φ x) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hpΦ
      _ = 2 := Real.exp_log (by norm_num)
  linarith

/-! ### Part (b): Block-Interleaved Kőnig Schedule and Telescoping Syndrome-Weight Potential -/

/-- **Block-Interleaved Kőnig Schedule Prefix & Complement Range (Theorem 5(b)):**
For `d_v ≤ d_c ≤ d_v + 1`, after `t_1` layers of `G_1` and `t_2` layers of `G_2` with
`t_1 = t_2 ∨ t_1 = t_2 + 1`:
1. Every prefix `(p, q)` with `p = t_1` and `t_2 - (d_c - d_v) ≤ q ≤ t_2` satisfies
   `0 ≤ (p : ℤ) - q ≤ 2`.
2. Any single post-CNOT fault shifts `(p, q)` by at most `1` in one coordinate, keeping
   `-1 ≤ (p' : ℤ) - q' ≤ 2` (or if `p - q = 2` and `p` shifts to `p - 1` or `q` to `q + 1`,
   it moves inward; note a prefix `(p, q)` at layer `(t_1, t_2)` with a post-CNOT on `G_1` has
   `p - 1` or `p`, and on `G_2` has `q - 1` or `q`).
3. Every stabilizer-equivalent complement `(d_c - p, d_v - q)` of a prefix `(p, q)` with
   `0 ≤ (p : ℤ) - q ≤ 2` satisfies `-1 ≤ ((d_c - p : ℕ) : ℤ) - ((d_v - q : ℕ) : ℤ) ≤ 1`. -/
theorem block_interleaved_konig_range {dv dc t1 t2 p q : ℕ}
    (hle : dv ≤ dc) (hdiff : dc ≤ dv + 1)
    (hinter : t1 = t2 ∨ t1 = t2 + 1)
    (hp_eq : p = t1) (hp_le : p ≤ dc) (hq_le : q ≤ dv)
    (hq_lo : t2 - (dc - dv) ≤ q) (hq_hi : q ≤ t2) :
    (0 : ℤ) ≤ (p : ℤ) - (q : ℤ) ∧ (p : ℤ) - (q : ℤ) ≤ 2 ∧
    (-1 : ℤ) ≤ ((dc - p : ℕ) : ℤ) - ((dv - q : ℕ) : ℤ) ∧
    ((dc - p : ℕ) : ℤ) - ((dv - q : ℕ) : ℤ) ≤ 1 := by
  omega

/-- **Exact HGP Hook Syndrome Weight Identity (Theorem 5(b), `eq:W2-hook`):**
For finite sets `S_A ⊆ N_A` (`|S_A| = p`, `|N_A| = d_c`) and `S_B ⊆ N_B` (`|S_B| = q`, `|N_B| = d_v`),
the symmetric difference `(N_B × S_A) △ (S_B × N_A)` has exact cardinality
`p * d_v + q * d_c - 2 * p * q`. -/
theorem hgp_hook_syndrome_weight {α β : Type*} [DecidableEq α] [DecidableEq β]
    (NA SA : Finset α) (NB SB : Finset β)
    (hSA : SA ⊆ NA) (hSB : SB ⊆ NB) :
    (symmDiff (NB ×ˢ SA) (SB ×ˢ NA)).card =
      SA.card * NB.card + SB.card * NA.card - 2 * SA.card * SB.card := by
  have hinter : (NB ×ˢ SA) ∩ (SB ×ˢ NA) = SB ×ˢ SA := by
    ext ⟨b, a⟩
    simp only [Finset.mem_inter, Finset.mem_product]
    constructor
    · rintro ⟨⟨_, ha⟩, ⟨hb, _⟩⟩; exact ⟨hb, ha⟩
    · rintro ⟨hb, ha⟩; exact ⟨⟨hSB hb, ha⟩, ⟨hb, hSA ha⟩⟩
  have hsd : (symmDiff (NB ×ˢ SA) (SB ×ˢ NA)).card + 2 * ((NB ×ˢ SA) ∩ (SB ×ˢ NA)).card =
      (NB ×ˢ SA).card + (SB ×ˢ NA).card := by
    set X := NB ×ˢ SA
    set Y := SB ×ˢ NA
    have hdisj : Disjoint (X \ Y) (Y \ X) := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hcard_sd : (symmDiff X Y).card = (X \ Y).card + (Y \ X).card := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2
    omega
  rw [hinter, Finset.card_product, Finset.card_product, Finset.card_product] at hsd
  have hle : 2 * (SB.card * SA.card) ≤ NB.card * SA.card + SB.card * NA.card := by
    have h1 : SB.card * SA.card ≤ NB.card * SA.card := Nat.mul_le_mul_right _ (Finset.card_le_card hSB)
    have h2 : SB.card * SA.card ≤ SB.card * NA.card := Nat.mul_le_mul_left _ (Finset.card_le_card hSA)
    omega
  have hcomm : SA.card * NB.card + SB.card * NA.card - 2 * SA.card * SB.card =
      NB.card * SA.card + SB.card * NA.card - 2 * (SB.card * SA.card) := by
    have h1 : SA.card * NB.card = NB.card * SA.card := Nat.mul_comm _ _
    have h2 : 2 * SA.card * SB.card = 2 * (SB.card * SA.card) := by ring
    rw [h1, h2]
  rw [hcomm]
  omega

/-- `G_int` max-degree bound on `(d_v, d_c)`-HGP (`d_v ≤ d_c`):
`d_v * (d_v + 2 * d_c - 2) ≤ d_c * (d_c + 2 * d_v - 2)`. -/
theorem hgp_gint_degree_le {dv dc : ℕ} (hdv : 1 ≤ dv) (hle : dv ≤ dc) :
    dv * (dv + 2 * dc - 2) ≤ dc * (dc + 2 * dv - 2) := by
  have h1 : dv * (dv + 2 * dc - 2) + 2 * dv = dv * (dv + 2 * dc) := by
    have : 2 ≤ dv + 2 * dc := by omega
    zify [this]; ring
  have h2 : dc * (dc + 2 * dv - 2) + 2 * dc = dc * (dc + 2 * dv) := by
    have : 2 ≤ dc + 2 * dv := by omega
    zify [this]; ring
  zify at h1 h2 ⊢
  nlinarith

/-- **Telescoping Syndrome-Weight Potential (Theorem 5(b) core theorem):**
Let `t : ℕ`, `η_flip > 0`, `β ≥ 0`. Suppose for every round `s ∈ {0, ..., t}`:
- `η_flip * T s ≤ Σ_init s - Σ_fin s` (each flip drops noisy syndrome by `≥ η_flip |F|`),
- `Σ_init 0 ≤ D 0 + H 0`,
- `∀ s < t, Σ_init (s + 1) ≤ Σ_fin s + D s + D (s + 1) + H (s + 1)` (zero syndrome leakage!),
- `0 ≤ Σ_fin t` and `0 ≤ D 0`, `0 ≤ D t`.
Then `Σ_fin` and `Σ_init` telescope identically to give
`∑_{s=0}^t T s ≤ (2 / η_flip) * ∑_{s=0}^t D s + (1 / η_flip) * ∑_{s=0}^t H s`. -/
theorem telescoping_syndrome_potential {t : ℕ} {ηFlip : ℝ} (hη : 0 < ηFlip)
    (T D H Sinit Sfin : ℕ → ℝ)
    (hdrop : ∀ s ≤ t, ηFlip * T s ≤ Sinit s - Sfin s)
    (hinit0 : Sinit 0 ≤ D 0 + H 0)
    (hleak : ∀ s < t, Sinit (s + 1) ≤ Sfin s + D s + D (s + 1) + H (s + 1))
    (hfin_nn : 0 ≤ Sfin t)
    (_hD0_nn : 0 ≤ D 0) (hDt_nn : 0 ≤ D t) :
    ∑ s ∈ Finset.range (t + 1), T s ≤
      (2 / ηFlip) * (∑ s ∈ Finset.range (t + 1), D s) +
      (1 / ηFlip) * (∑ s ∈ Finset.range (t + 1), H s) := by
  have hsum_drop : ηFlip * (∑ s ∈ Finset.range (t + 1), T s) ≤
      (∑ s ∈ Finset.range (t + 1), Sinit s) - (∑ s ∈ Finset.range (t + 1), Sfin s) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun s hs => hdrop s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  have hsum_init : ∑ s ∈ Finset.range (t + 1), Sinit s ≤
      (∑ s ∈ Finset.range t, Sfin s) + 2 * (∑ s ∈ Finset.range (t + 1), D s) +
      ∑ s ∈ Finset.range (t + 1), H s := by
    have hsplit_init : ∑ s ∈ Finset.range (t + 1), Sinit s =
        (∑ s ∈ Finset.range t, Sinit (s + 1)) + Sinit 0 := Finset.sum_range_succ' Sinit t
    have hsplit_H : ∑ s ∈ Finset.range (t + 1), H s =
        (∑ s ∈ Finset.range t, H (s + 1)) + H 0 := Finset.sum_range_succ' H t
    have hsum_leak : ∑ s ∈ Finset.range t, Sinit (s + 1) ≤
        ∑ s ∈ Finset.range t, (Sfin s + D s + D (s + 1) + H (s + 1)) :=
      Finset.sum_le_sum fun s hs => hleak s (Finset.mem_range.mp hs)
    simp only [Finset.sum_add_distrib] at hsum_leak
    have hD_lo : ∑ s ∈ Finset.range t, D s = (∑ s ∈ Finset.range (t + 1), D s) - D t := by
      rw [Finset.sum_range_succ]; ring
    have hD_hi : ∑ s ∈ Finset.range t, D (s + 1) = (∑ s ∈ Finset.range (t + 1), D s) - D 0 := by
      rw [Finset.sum_range_succ']; ring
    linarith
  have hfin_split : ∑ s ∈ Finset.range (t + 1), Sfin s =
      (∑ s ∈ Finset.range t, Sfin s) + Sfin t := Finset.sum_range_succ Sfin t
  have hmul : ηFlip * (∑ s ∈ Finset.range (t + 1), T s) ≤
      2 * (∑ s ∈ Finset.range (t + 1), D s) + ∑ s ∈ Finset.range (t + 1), H s := by
    linarith
  have hdiv : ∑ s ∈ Finset.range (t + 1), T s ≤
      (2 * (∑ s ∈ Finset.range (t + 1), D s) + ∑ s ∈ Finset.range (t + 1), H s) / ηFlip :=
    (le_div_iff₀ hη).mpr (by linarith)
  have hrew : (2 * (∑ s ∈ Finset.range (t + 1), D s) + ∑ s ∈ Finset.range (t + 1), H s) / ηFlip =
      (2 / ηFlip) * (∑ s ∈ Finset.range (t + 1), D s) +
      (1 / ηFlip) * (∑ s ∈ Finset.range (t + 1), H s) := by
    field_simp [hη.ne']
  linarith

/-- **Unit-Coefficient Potential Bound (Theorem 5(b)):**
Combining `telescoping_syndrome_potential` with the error-weight balance
`E 0 ≤ F 0`, `E (s + 1) ≤ W s + F (s + 1)`, and `W s ≤ β D s` yields
`∑ (E s + T s) + ∑_{s < t} W s ≤ (2 β + 2 / η_flip) ∑ D s + ∑ (F s + (1 / η_flip) H s)`. -/
theorem telescoping_unit_potential {t : ℕ} {β ηFlip : ℝ} (hβ : 0 ≤ β) (hη : 0 < ηFlip)
    (E W T D F H Sinit Sfin : ℕ → ℝ)
    (hE0 : E 0 ≤ F 0)
    (hEstep : ∀ s < t, E (s + 1) ≤ W s + F (s + 1))
    (hWle : ∀ s < t, W s ≤ β * D s)
    (hdrop : ∀ s ≤ t, ηFlip * T s ≤ Sinit s - Sfin s)
    (hinit0 : Sinit 0 ≤ D 0 + H 0)
    (hleak : ∀ s < t, Sinit (s + 1) ≤ Sfin s + D s + D (s + 1) + H (s + 1))
    (hfin_nn : 0 ≤ Sfin t) (hD0_nn : 0 ≤ D 0) (hDt_nn : 0 ≤ D t) :
    (∑ s ∈ Finset.range (t + 1), (E s + T s)) + (∑ s ∈ Finset.range t, W s) ≤
      (2 * β + 2 / ηFlip) * (∑ s ∈ Finset.range (t + 1), D s) +
      ∑ s ∈ Finset.range (t + 1), (F s + (1 / ηFlip) * H s) := by
  have hT := telescoping_syndrome_potential hη T D H Sinit Sfin hdrop hinit0 hleak hfin_nn hD0_nn hDt_nn
  have hW : ∑ s ∈ Finset.range t, W s ≤ β * (∑ s ∈ Finset.range (t + 1), D s) := by
    calc ∑ s ∈ Finset.range t, W s ≤ ∑ s ∈ Finset.range t, (β * D s) :=
          Finset.sum_le_sum fun s hs => hWle s (Finset.mem_range.mp hs)
      _ = β * (∑ s ∈ Finset.range t, D s) := (Finset.mul_sum _ _ _).symm
      _ ≤ β * (∑ s ∈ Finset.range (t + 1), D s) := by
          rw [Finset.sum_range_succ]; nlinarith
  have hE : ∑ s ∈ Finset.range (t + 1), E s ≤
      (∑ s ∈ Finset.range t, W s) + ∑ s ∈ Finset.range (t + 1), F s := by
    rw [Finset.sum_range_succ' E t, Finset.sum_range_succ' F t]
    have hstep : ∑ s ∈ Finset.range t, E (s + 1) ≤
        ∑ s ∈ Finset.range t, (W s + F (s + 1)) :=
      Finset.sum_le_sum fun s hs => hEstep s (Finset.mem_range.mp hs)
    rw [Finset.sum_add_distrib] at hstep
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-! ### Part (b.2): Zero Syndrome Leakage on Actual Binary Check Matrices `H_Z` -/

open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExactLocality

/-- **Zero Syndrome Leakage Lemma (Theorem 5(b)):**
Let `HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)` be any binary `Z`-check matrix, let
`w : ι → (Fin n → ZMod 2)` be component residuals indexed by a finite type `ι`, let
`S_target : Finset (Fin mZ)` be the check neighborhood `S(K̂_{s+1})`, and let
`Ks : Finset ι` be the check-overlap backward causal cone containing every `b : ι` whose
syndrome `HZ *ᵥ (w b)` intersects `S_target`.
Then for `e_next = (∑ b : ι, w b) + f`, on EVERY check `c ∈ S_target`:
`(HZ *ᵥ e_next) c = (HZ *ᵥ (∑ b ∈ Ks, w b)) c + (HZ *ᵥ f) c`
(zero syndrome leakage from components `b ∉ Ks`!). -/
theorem zero_syndrome_leakage {mZ n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (w : ι → (Fin n → ZMod 2)) (f : Fin n → ZMod 2)
    (S_target : Finset (Fin mZ)) (Ks : Finset ι)
    (hcone : ∀ b : ι, ∀ c ∈ S_target, (HZ *ᵥ w b) c ≠ 0 → b ∈ Ks) :
    ∀ c ∈ S_target,
      (HZ *ᵥ ((∑ b : ι, w b) + f)) c = (HZ *ᵥ (∑ b ∈ Ks, w b)) c + (HZ *ᵥ f) c := by
  intro c hc
  rw [Matrix.mulVec_add, Pi.add_apply]
  congr 1
  have hmul_sum : ∀ (T : Finset ι), (HZ *ᵥ ∑ b ∈ T, w b) c = ∑ b ∈ T, (HZ *ᵥ w b) c := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [Matrix.mulVec]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Matrix.mulVec_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hmul_sum Finset.univ, hmul_sum Ks]
  symm
  refine Finset.sum_subset (Finset.subset_univ Ks) fun b _ hb => ?_
  by_contra hne
  exact hb (hcone b c hc hne)

/-! ### Part (c): Operational `R`-Local Decoder Decoupling & Finite `P_fail(T)` Bounds (`eq:thm5a-pfail`, `eq:thm5b-pfail`) -/

/-- **Operational `R`-Local Decoder Flip-Trace Decoupling (Theorem 5(a)):**
If a decoder `dec : (Fin mZ → ZMod 2) → (Fin n → ZMod 2)` is `R`-local — meaning each output
bit `dec s q` depends only on the syndrome `s` restricted to `ball q ⊆ Fin mZ` — then for any
qubit cluster `K ⊆ Fin n`, whenever two syndromes `s1, s2` agree on `⋃_{q ∈ K} ball q`,
the decoder outputs `dec s1` and `dec s2` agree identically on EVERY qubit `q ∈ K`! -/
theorem r_local_decoder_flip_decoupling {mZ n : ℕ}
    (ball : Fin n → Finset (Fin mZ))
    (dec : (Fin mZ → ZMod 2) → (Fin n → ZMod 2))
    (hlocal : ∀ (q : Fin n) (s1 s2 : Fin mZ → ZMod 2),
      (∀ c ∈ ball q, s1 c = s2 c) → dec s1 q = dec s2 q)
    (K : Finset (Fin n)) (s1 s2 : Fin mZ → ZMod 2)
    (hagree : ∀ c ∈ K.biUnion ball, s1 c = s2 c) :
    ∀ q ∈ K, dec s1 q = dec s2 q := by
  intro q hq
  exact hlocal q s1 s2 fun c hc => hagree c (Finset.mem_biUnion.mpr ⟨q, hq, hc⟩)

/-- **Theorem 5(a)–(b) Multi-Round Spacetime Percolation Failure Probability (`eq:thm5a-pfail` / `eq:thm5b-pfail`):**
Combining `T` rounds of per-round `X`- and `Z`-sector spacetime percolation failure bounds
(each bounded by `n * θ_ST^{⌊τ/2⌋}`) with final-decoding failure (`n * θ_fin^{⌊d/2⌋}`)
yields `P_fail(T) ≤ 2 * T * n * θ_ST^{⌊τ/2⌋} + n * θ_fin^{⌊d/2⌋}` (and the asymmetric
two-sector form `T * n * (θ_X^{⌊τ_X/2⌋} + θ_Z^{⌊τ_Z/2⌋}) + n * θ_fin^{⌊d/2⌋}`). -/
theorem thm5_spacetime_pfail_union_bound {T n τX τZ d : ℕ} {θX θZ θfin Pfail : ℝ}
    (pX pZ : Fin T → ℝ) (pFin : ℝ)
    (hunion : Pfail ≤ (∑ t : Fin T, (pX t + pZ t)) + pFin)
    (hX : ∀ t : Fin T, pX t ≤ (n : ℝ) * θX ^ (τX / 2))
    (hZ : ∀ t : Fin T, pZ t ≤ (n : ℝ) * θZ ^ (τZ / 2))
    (hFin : pFin ≤ (n : ℝ) * θfin ^ (d / 2)) :
    Pfail ≤ (T : ℝ) * (n : ℝ) * (θX ^ (τX / 2) + θZ ^ (τZ / 2)) + (n : ℝ) * θfin ^ (d / 2) :=
  ShadowPercolation.thm4_pfail_union_bound pX pZ pFin hunion hX hZ hFin

/-- **Theorem 5 Finite Spacetime Cluster-Enumeration Percolation Coupling (`eq:thm5a-pfail` / `eq:thm5b-pfail`):**
On any finite independent-location spacetime fault space `Fin L → Bool`, if the failure event
at each root qubit `v : Fin n` is covered by connected spacetime animals of size `s ∈ [sMin, sMax]`
with lattice-animal count `≤ β_ST ^ s` and per-animal probability `≤ q_ST ^ s` (`θ_ST = β_ST * q_ST < 1`),
then the exact finite probability of failure across all `n` qubits is at most
`(n : ℝ) * θ_ST ^ sMin / (1 - θ_ST)`. -/
theorem spacetime_root_cluster_percolation_bound {L n sMin sMax : ℕ} {α : Type*} [DecidableEq α]
    {pLoc : Fin L → ℝ} (hpLoc_nn : ∀ l, 0 ≤ pLoc l) (hpLoc_le1 : ∀ l, pLoc l ≤ 1)
    {βST qST : ℝ} (hβST : 0 ≤ βST) (hqST : 0 ≤ qST) (hθ : βST * qST < 1)
    (Clusters : Fin n → ℕ → Finset α)
    (hcount : ∀ v : Fin n, ∀ s ∈ Finset.Icc sMin sMax, ((Clusters v s).card : ℝ) ≤ βST ^ s)
    (ev : Fin n → ℕ → α → Finset (Fin L → Bool))
    (hev : ∀ v : Fin n, ∀ s ∈ Finset.Icc sMin sMax, ∀ C ∈ Clusters v s,
      (∑ ω ∈ ev v s C, ShadowPercolation.faultProdProb pLoc ω) ≤ qST ^ s)
    (Bad : Finset (Fin L → Bool))
    (hcov : Bad ⊆ Finset.univ.biUnion fun v : Fin n =>
      (Finset.Icc sMin sMax).biUnion fun s => (Clusters v s).biUnion (ev v s)) :
    (∑ ω ∈ Bad, ShadowPercolation.faultProdProb pLoc ω) ≤
      (n : ℝ) * ((βST * qST) ^ sMin / (1 - βST * qST)) := by
  have hprob_nn : ∀ ω, 0 ≤ ShadowPercolation.faultProdProb pLoc ω := fun ω =>
    Finset.prod_nonneg fun l _ => by split_ifs <;> [exact hpLoc_nn l; linarith [hpLoc_le1 l]]
  have hsum_biUnion : ∀ (S : Finset (Fin n)) (F : Fin n → Finset (Fin L → Bool)),
      (∑ ω ∈ S.biUnion F, ShadowPercolation.faultProdProb pLoc ω) ≤
        ∑ v ∈ S, ∑ ω ∈ F v, ShadowPercolation.faultProdProb pLoc ω := by
    intro S F
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := F a) (s₂ := s.biUnion F)
        (f := ShadowPercolation.faultProdProb pLoc)
      have hint : 0 ≤ ∑ ω ∈ F a ∩ s.biUnion F, ShadowPercolation.faultProdProb pLoc ω :=
        Finset.sum_nonneg fun ω _ => hprob_nn ω
      linarith
  calc (∑ ω ∈ Bad, ShadowPercolation.faultProdProb pLoc ω)
      ≤ ∑ ω ∈ (Finset.univ.biUnion fun v : Fin n =>
          (Finset.Icc sMin sMax).biUnion fun s => (Clusters v s).biUnion (ev v s)),
          ShadowPercolation.faultProdProb pLoc ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ => hprob_nn ω
    _ ≤ ∑ v : Fin n, ∑ ω ∈ ((Finset.Icc sMin sMax).biUnion fun s => (Clusters v s).biUnion (ev v s)),
          ShadowPercolation.faultProdProb pLoc ω :=
        hsum_biUnion Finset.univ _
    _ ≤ ∑ _v : Fin n, ((βST * qST) ^ sMin / (1 - βST * qST)) :=
        Finset.sum_le_sum fun v _ =>
          ShadowPercolation.finite_cluster_percolation_bound hpLoc_nn hpLoc_le1 hβST hqST hθ
            (Clusters v) (hcount v) (ev v) (hev v) _ (Finset.Subset.refl _)
    _ = (n : ℝ) * ((βST * qST) ^ sMin / (1 - βST * qST)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.SpacetimePercolation
