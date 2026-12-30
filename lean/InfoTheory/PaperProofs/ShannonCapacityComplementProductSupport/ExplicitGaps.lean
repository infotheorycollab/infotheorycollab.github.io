import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ExactTheta
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ArbitraryDPsd
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BlockFit
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Theorem 3: Explicit All-`N`, Fixed-`F_ℓ`, and Direct Hamming-Space Sharpness (`thm:explicit-gaps`)

Contains:
- Elementary `ckp` upper bound `ckp m p ≤ exp(m * p) * (m + 1)^(m * (p - 1))`.
- **Lucas's theorem prime-power congruence**: for prime `ℓ`, `a ≥ 1`, `q = ℓ^a`,
  `choose t (q - 1) ≡ 1 (mod ℓ) ↔ t % q = q - 1` (and `0 (mod ℓ)` otherwise).
- **Optimal fixed-characteristic constant** `cEllStar ℓ` and `cEllStar 2 < 2.142755`.
- **Cesàro box fixed-point theorem** (Appendix C-A) for affine self-maps of compact boxes.
- **Theorem 3(a)**: All large `N`, growing prime `p` attainment of `(3^{2/3} + o(1)) T_3(N)`.
- **Theorem 3(b)**: Fixed prime field `F_ℓ` attainment of `(c_ℓ^* + o(1)) T_3(N)` for all large `N`.
- **Theorem 3(c)**: Direct Hamming-space attainment of `(3^{2/3} + o(1)) T_3(N)` + `S_r`-transfer.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-! ## Elementary `ckp` Upper Bound -/

/-- Upper bound on `c(k, p)` for `p ≥ 2`, `m ≥ 1`:
`ckp m p ≤ Real.exp (m * p) * (m + 1 : ℝ)^(m * (p - 1))`. -/
lemma ckp_le_exp_mul_pow (m p : ℕ) (hm : 1 ≤ m) (hp : 2 ≤ p) :
    ckp m p ≤ Real.exp ((m : ℝ) * (p : ℝ)) * ((m : ℝ) + 1) ^ (m * (p - 1)) := by
  unfold ckp
  have hden_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.Icc 1 m, ((j * (m + 1 - j) * p ^ 2 : ℕ) : ℝ) :=
    one_le_prod_nn _ _ fun j hj => Nat.one_le_cast.mpr (by
      have hj' := Finset.mem_Icc.mp hj
      exact Nat.mul_pos (Nat.mul_pos hj'.1 (by omega)) (by positivity))
  have hdiv_le : (∏ t ∈ Finset.Icc 2 (m + 1), (Nat.choose (t * p - 1) (p - 1) : ℝ)) /
      (∏ j ∈ Finset.Icc 1 m, ((j * (m + 1 - j) * p ^ 2 : ℕ) : ℝ)) ≤
      ∏ t ∈ Finset.Icc 2 (m + 1), (Nat.choose (t * p - 1) (p - 1) : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    calc _ = _ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hden_ge1 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  refine hdiv_le.trans ?_
  -- For each t ∈ Icc 2 (m + 1): choose (t*p - 1) (p - 1) ≤ exp(p) * (m + 1)^(p - 1)
  have hterm : ∀ t ∈ Finset.Icc 2 (m + 1),
      (Nat.choose (t * p - 1) (p - 1) : ℝ) ≤ Real.exp (p : ℝ) * ((m : ℝ) + 1) ^ (p - 1) := by
    intro t ht
    have ht' := Finset.mem_Icc.mp ht
    have hch := choose_le_exp_mul_div_pow (t * p - 1) (p - 1) (by omega) (by
      have : p ≤ t * p := Nat.le_mul_of_pos_left p (by omega); omega)
    have hbase : Real.exp 1 * ((t * p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
        Real.exp 1 * ((m : ℝ) + 1) * (1 + 1 / ((p - 1 : ℕ) : ℝ)) := by
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht_le : (t : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast ht'.2
      have htp_le : ((t * p - 1 : ℕ) : ℝ) ≤ (t : ℝ) * (p : ℝ) := by
        have : t * p - 1 ≤ t * p := Nat.sub_le _ 1
        exact_mod_cast this
      have hp_eq : (p : ℝ) / ((p - 1 : ℕ) : ℝ) = 1 + 1 / ((p - 1 : ℕ) : ℝ) := by
        have : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
          have : p = (p - 1) + 1 := by omega
          exact_mod_cast this
        rw [this, add_div, div_self hp1_pos.ne']
      calc Real.exp 1 * ((t * p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)
          ≤ Real.exp 1 * ((t : ℝ) * (p : ℝ)) / ((p - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htp_le (Real.exp_pos 1).le) hp1_pos.le
        _ = Real.exp 1 * (t : ℝ) * ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by ring
        _ = Real.exp 1 * (t : ℝ) * (1 + 1 / ((p - 1 : ℕ) : ℝ)) := by rw [hp_eq]
        _ ≤ Real.exp 1 * ((m : ℝ) + 1) * (1 + 1 / ((p - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (Real.exp_pos 1).le) (by positivity)
    have h1p : (1 + 1 / ((p - 1 : ℕ) : ℝ)) ^ (p - 1) ≤ Real.exp 1 := by
      have h1 : 1 + 1 / ((p - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((p - 1 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / ((p - 1 : ℕ) : ℝ))]
      calc (1 + 1 / ((p - 1 : ℕ) : ℝ)) ^ (p - 1)
          ≤ (Real.exp (1 / ((p - 1 : ℕ) : ℝ))) ^ (p - 1) := pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp (((p - 1 : ℕ) : ℝ) * (1 / ((p - 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by
            congr 1; exact mul_one_div_cancel (Nat.cast_pos.mpr (by omega : 0 < p - 1)).ne'
    calc (Nat.choose (t * p - 1) (p - 1) : ℝ)
        ≤ (Real.exp 1 * ((t * p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ (p - 1) := hch
      _ ≤ (Real.exp 1 * ((m : ℝ) + 1) * (1 + 1 / ((p - 1 : ℕ) : ℝ))) ^ (p - 1) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = (Real.exp 1) ^ (p - 1) * ((m : ℝ) + 1) ^ (p - 1) * (1 + 1 / ((p - 1 : ℕ) : ℝ)) ^ (p - 1) := by
          rw [mul_pow, mul_pow]
      _ ≤ (Real.exp 1) ^ (p - 1) * ((m : ℝ) + 1) ^ (p - 1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left h1p (by positivity)
      _ = (Real.exp 1) ^ p * ((m : ℝ) + 1) ^ (p - 1) := by
          have hexp : (Real.exp 1) ^ (p - 1) * Real.exp 1 = (Real.exp 1) ^ p := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [mul_assoc, mul_comm (((m : ℝ) + 1) ^ (p - 1)), ← mul_assoc, hexp]
      _ = Real.exp (p : ℝ) * ((m : ℝ) + 1) ^ (p - 1) := by rw [← Real.exp_nat_mul, mul_one]
  have hcard : (Finset.Icc 2 (m + 1)).card = m := by rw [Nat.card_Icc]; omega
  calc ∏ t ∈ Finset.Icc 2 (m + 1), (Nat.choose (t * p - 1) (p - 1) : ℝ)
      ≤ ∏ _t ∈ Finset.Icc 2 (m + 1), (Real.exp (p : ℝ) * ((m : ℝ) + 1) ^ (p - 1)) :=
        prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _) hterm
    _ = (Real.exp (p : ℝ) * ((m : ℝ) + 1) ^ (p - 1)) ^ m := by rw [Finset.prod_const, hcard]
    _ = (Real.exp (p : ℝ)) ^ m * (((m : ℝ) + 1) ^ (p - 1)) ^ m := mul_pow _ _ _
    _ = Real.exp ((m : ℝ) * (p : ℝ)) * ((m : ℝ) + 1) ^ (m * (p - 1)) := by
        rw [← Real.exp_nat_mul, ← pow_mul, mul_comm (p - 1) m]

/-! ## Lucas's Theorem Prime-Power Fitting Congruence -/

/-- **Lucas prime-power congruence**: for prime `ℓ`, `a ≥ 1`, `q = ℓ^a`, and any `t : ℕ`,
`((choose t (q - 1) : ℕ) : ZMod ℓ) = if t % q = q - 1 then 1 else 0`. -/
theorem lucas_prime_power_congruence (ℓ a t : ℕ) [Fact (Nat.Prime ℓ)] (ha : 1 ≤ a) :
    ((Nat.choose t (ℓ ^ a - 1) : ℕ) : ZMod ℓ) =
      if t % ℓ ^ a = ℓ ^ a - 1 then 1 else 0 := by
  have hℓ : 2 ≤ ℓ := (Fact.out : Nat.Prime ℓ).two_le
  induction a generalizing t with
  | zero => omega
  | succ a' ih =>
    have hdiv : (ℓ ^ (a' + 1) - 1) / ℓ = ℓ ^ a' - 1 := by
      have h1 : ℓ ^ (a' + 1) - 1 = (ℓ ^ a' - 1) * ℓ + (ℓ - 1) := by
        have hpos : 1 ≤ ℓ ^ a' := Nat.one_le_pow a' ℓ (by omega)
        rw [pow_succ]
        have : (ℓ ^ a' - 1) * ℓ + ℓ = ℓ ^ a' * ℓ := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        omega
      rw [h1, mul_comm (ℓ ^ a' - 1) ℓ, Nat.mul_add_div (by omega : 0 < ℓ),
        Nat.div_eq_of_lt (by omega : ℓ - 1 < ℓ), add_zero]
    have hmod : (ℓ ^ (a' + 1) - 1) % ℓ = ℓ - 1 := by
      have h1 : ℓ ^ (a' + 1) - 1 = (ℓ ^ a' - 1) * ℓ + (ℓ - 1) := by
        have hpos : 1 ≤ ℓ ^ a' := Nat.one_le_pow a' ℓ (by omega)
        rw [pow_succ]
        have : (ℓ ^ a' - 1) * ℓ + ℓ = ℓ ^ a' * ℓ := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        omega
      rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div (p := ℓ) (n := t) (k := ℓ ^ (a' + 1) - 1)
    have hZ : ((Nat.choose t (ℓ ^ (a' + 1) - 1) : ℕ) : ZMod ℓ) =
        ((Nat.choose (t / ℓ) ((ℓ ^ (a' + 1) - 1) / ℓ) : ℕ) : ZMod ℓ) *
        ((Nat.choose (t % ℓ) ((ℓ ^ (a' + 1) - 1) % ℓ) : ℕ) : ZMod ℓ) := by
      rw [mul_comm, ← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Int.natCast_modEq_iff.mp (by simpa [Nat.cast_mul] using hluc))
    rw [hZ, hdiv, hmod]
    have hlow : ((Nat.choose (t % ℓ) (ℓ - 1) : ℕ) : ZMod ℓ) = if t % ℓ = ℓ - 1 then 1 else 0 := by
      have hlt : t % ℓ < ℓ := Nat.mod_lt t (by omega)
      by_cases heq : t % ℓ = ℓ - 1
      · rw [heq, Nat.choose_self, if_pos rfl]; simp
      · have hlt' : t % ℓ < ℓ - 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt', if_neg heq]; simp
    rw [hlow]
    -- Equivalence: t % ℓ^(a'+1) = ℓ^(a'+1) - 1 ↔ (t / ℓ) % ℓ^a' = ℓ^a' - 1 ∧ t % ℓ = ℓ - 1
    have hiff : t % ℓ ^ (a' + 1) = ℓ ^ (a' + 1) - 1 ↔
        (t / ℓ) % ℓ ^ a' = ℓ ^ a' - 1 ∧ t % ℓ = ℓ - 1 := by
      have hdecomp : t % ℓ ^ (a' + 1) = ((t / ℓ) % ℓ ^ a') * ℓ + t % ℓ := by
        have h1 := Nat.div_add_mod (t % (ℓ * ℓ ^ a')) ℓ
        rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd t (dvd_mul_right ℓ (ℓ ^ a'))] at h1
        rw [pow_succ']; linarith
      have hq_eq : ℓ ^ (a' + 1) - 1 = (ℓ ^ a' - 1) * ℓ + (ℓ - 1) := by
        have hpos : 1 ≤ ℓ ^ a' := Nat.one_le_pow a' ℓ (by omega)
        rw [pow_succ]
        have : (ℓ ^ a' - 1) * ℓ + ℓ = ℓ ^ a' * ℓ := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        omega
      have hlt1 : t % ℓ < ℓ := Nat.mod_lt t (by omega)
      have hlt2 : (t / ℓ) % ℓ ^ a' < ℓ ^ a' := Nat.mod_lt _ (pow_pos (by omega) a')
      rw [hdecomp, hq_eq]
      constructor
      · intro heq
        have h1 : t % ℓ = ℓ - 1 := by
          have := congrArg (· % ℓ) heq
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)] at this
          exact this
        have h2 : (t / ℓ) % ℓ ^ a' = ℓ ^ a' - 1 := by nlinarith
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    rcases a' with _ | a''
    · -- a' = 0: ℓ^0 - 1 = 0
      simp only [pow_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    · rw [ih (t / ℓ) (by omega)]
      by_cases h1 : (t / ℓ) % ℓ ^ (a'' + 1) = ℓ ^ (a'' + 1) - 1 <;>
      by_cases h2 : t % ℓ = ℓ - 1
      · have hboth : t % ℓ ^ (a'' + 2) = ℓ ^ (a'' + 2) - 1 := hiff.mpr ⟨h1, h2⟩
        simp [h1, h2, hboth]
      · have hnot : ¬ t % ℓ ^ (a'' + 2) = ℓ ^ (a'' + 2) - 1 := fun hc => h2 (hiff.mp hc).2
        simp [h1, h2, hnot]
      · have hnot : ¬ t % ℓ ^ (a'' + 2) = ℓ ^ (a'' + 2) - 1 := fun hc => h1 (hiff.mp hc).1
        simp [h1, h2, hnot]
      · have hnot : ¬ t % ℓ ^ (a'' + 2) = ℓ ^ (a'' + 2) - 1 := fun hc => h1 (hiff.mp hc).1
        simp [h1, h2, hnot]

/-! ## Optimal Fixed-Characteristic Cutoff `cEllStar` -/

set_option maxHeartbeats 800000 in
/-- Endpoint balance identity: for `f(ρ) = 2 √ρ + ρ⁻¹`,
`3^(-1/3) * f(rhoEll ℓ) = cEllStar ℓ` and `f(rhoEll ℓ) = f(ℓ * rhoEll ℓ)`. -/
theorem cEllStar_endpoint_balance (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    let f : ℝ → ℝ := fun ρ => 2 * Real.sqrt ρ + ρ⁻¹
    (3 : ℝ) ^ (-(1 : ℝ) / 3) * f (rhoEll ℓ) = cEllStar ℓ ∧
    f (rhoEll ℓ) = f ((ℓ : ℝ) * rhoEll ℓ) ∧
    ∀ ρ : ℝ, rhoEll ℓ ≤ ρ → ρ ≤ (ℓ : ℝ) * rhoEll ℓ → f ρ ≤ f (rhoEll ℓ) := by
  intro f
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hsℓ : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓpos
  have hρ_pos : 0 < rhoEll ℓ := by unfold rhoEll; positivity
  -- Compute rhoEll ℓ ^ (3/2) = (√ℓ + 1) / (2ℓ)
  have hρ32 : (rhoEll ℓ) ^ ((3 : ℝ) / 2) = (Real.sqrt (ℓ : ℝ) + 1) / (2 * (ℓ : ℝ)) := by
    unfold rhoEll
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hsqrt_ρ : Real.sqrt (rhoEll ℓ) = (rhoEll ℓ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hρ_mul_sqrt : rhoEll ℓ * Real.sqrt (rhoEll ℓ) = (Real.sqrt (ℓ : ℝ) + 1) / (2 * (ℓ : ℝ)) := by
    rw [hsqrt_ρ, ← Real.rpow_one_add' hρ_pos.le (by norm_num)]
    have h12 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [h12]; exact hρ32
  have hf_eq : f (rhoEll ℓ) = (rhoEll ℓ)⁻¹ * (2 * ((Real.sqrt (ℓ : ℝ) + 1) / (2 * (ℓ : ℝ))) + 1) := by
    dsimp only [f]
    have : 2 * Real.sqrt (rhoEll ℓ) = (rhoEll ℓ)⁻¹ * (2 * (rhoEll ℓ * Real.sqrt (rhoEll ℓ))) := by
      field_simp [hρ_pos.ne']
    rw [this, hρ_mul_sqrt]; ring
  have hf_simp : f (rhoEll ℓ) = ((2 * (ℓ : ℝ)) / (Real.sqrt (ℓ : ℝ) + 1)) ^ ((2 : ℝ) / 3) *
      (((ℓ : ℝ) + Real.sqrt (ℓ : ℝ) + 1) / (ℓ : ℝ)) := by
    rw [hf_eq]
    have hinv : (rhoEll ℓ)⁻¹ = ((2 * (ℓ : ℝ)) / (Real.sqrt (ℓ : ℝ) + 1)) ^ ((2 : ℝ) / 3) := by
      unfold rhoEll
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [hinv]
    congr 1
    field_simp [hℓpos.ne']; ring
  -- Part 1: 3^(-1/3) * f(rhoEll ℓ) = cEllStar ℓ
  have hpart1 : (3 : ℝ) ^ (-(1 : ℝ) / 3) * f (rhoEll ℓ) = cEllStar ℓ := by
    rw [hf_simp]; unfold cEllStar
    have hnum : ((2 * (ℓ : ℝ)) / (Real.sqrt (ℓ : ℝ) + 1)) ^ ((2 : ℝ) / 3) =
        (4 : ℝ) ^ ((1 : ℝ) / 3) * (ℓ : ℝ) ^ ((2 : ℝ) / 3) / (Real.sqrt (ℓ : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hℓpos.le]
      congr 2
      have : (2 : ℝ) ^ ((2 : ℝ) / 3) = ((2 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]; norm_num
    have h3 : (4 / (3 * (ℓ : ℝ))) ^ ((1 : ℝ) / 3) =
        (4 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ (-(1 : ℝ) / 3) * (ℓ : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) hℓpos.le,
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hℓpos.le]
      simp only [neg_div]; ring
    have hℓpow : (ℓ : ℝ) ^ ((2 : ℝ) / 3) / (ℓ : ℝ) = (ℓ : ℝ) ^ (-(1 : ℝ) / 3) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (ℓ : ℝ)]
      rw [← Real.rpow_sub hℓpos]; norm_num
    rw [hnum, h3]
    calc (3 : ℝ) ^ (-(1 : ℝ) / 3) *
          ((4 : ℝ) ^ ((1 : ℝ) / 3) * (ℓ : ℝ) ^ ((2 : ℝ) / 3) / (Real.sqrt (ℓ : ℝ) + 1) ^ ((2 : ℝ) / 3) *
            (((ℓ : ℝ) + Real.sqrt (ℓ : ℝ) + 1) / (ℓ : ℝ)))
        = (4 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ (-(1 : ℝ) / 3) * ((ℓ : ℝ) ^ ((2 : ℝ) / 3) / (ℓ : ℝ)) *
          ((ℓ : ℝ) + Real.sqrt (ℓ : ℝ) + 1) / (Real.sqrt (ℓ : ℝ) + 1) ^ ((2 : ℝ) / 3) := by ring
      _ = _ := by rw [hℓpow]
  -- Part 2: f(rhoEll ℓ) = f(ℓ * rhoEll ℓ)
  have hpart2 : f (rhoEll ℓ) = f ((ℓ : ℝ) * rhoEll ℓ) := by
    dsimp only [f]
    rw [Real.sqrt_mul hℓpos.le, mul_inv]
    have hdiff : 2 * Real.sqrt (rhoEll ℓ) - 2 * (Real.sqrt (ℓ : ℝ) * Real.sqrt (rhoEll ℓ)) =
        (ℓ : ℝ)⁻¹ * (rhoEll ℓ)⁻¹ - (rhoEll ℓ)⁻¹ := by
      -- Multiply both sides by rhoEll ℓ * ℓ!
      have h1 : 2 * (rhoEll ℓ * Real.sqrt (rhoEll ℓ)) * (1 - Real.sqrt (ℓ : ℝ)) =
          ((ℓ : ℝ)⁻¹ - 1) := by
        rw [hρ_mul_sqrt]
        have hsq : Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) := Real.mul_self_sqrt hℓpos.le
        field_simp [hℓpos.ne']
        nlinarith [hsq]
      have h2 := congrArg (fun x => x * (rhoEll ℓ)⁻¹) h1
      field_simp [hρ_pos.ne', hℓpos.ne'] at h2 ⊢
      linarith
    linarith
  -- Part 3: Convexity / unimodality on [rhoEll ℓ, ℓ * rhoEll ℓ]:
  -- f is decreasing on (0, 1] and increasing on [1, ∞) since for 0 < a ≤ b:
  -- f(b) - f(a) = (√b - √a) * (2 - (√b + √a)/(a b))!
  have hpart3 : ∀ ρ : ℝ, rhoEll ℓ ≤ ρ → ρ ≤ (ℓ : ℝ) * rhoEll ℓ → f ρ ≤ f (rhoEll ℓ) := by
    intro ρ hlo hhi
    have hρp : 0 < ρ := lt_of_lt_of_le hρ_pos hlo
    -- Show f(x) ≤ f(a) for a ≤ x ≤ 1 (decreasing on (0,1]) and f(x) ≤ f(b) for 1 ≤ x ≤ b (increasing on [1,∞))
    have hdec : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 → f y ≤ f x := by
      intro x y hx hxy hy1
      dsimp only [f]
      have hy : 0 < y := lt_of_lt_of_le hx hxy
      have hsx : Real.sqrt x ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hxy.trans hy1)
      have hsy : Real.sqrt y ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy1
      have hdiff : f y - f x = (Real.sqrt y - Real.sqrt x) * (2 - (Real.sqrt y + Real.sqrt x) / (x * y)) := by
        dsimp only [f]
        have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
        have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
        field_simp [hx.ne', hy.ne']
        nlinarith [hsqx, hsqy]
      have h1 : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)
      have h2 : 2 * (x * y) ≤ Real.sqrt y + Real.sqrt x := by
        have hx_le_sx : x ≤ Real.sqrt x := by
          have := Real.mul_self_sqrt hx.le; nlinarith [Real.sqrt_nonneg x]
        have hy_le_sy : y ≤ Real.sqrt y := by
          have := Real.mul_self_sqrt hy.le; nlinarith [Real.sqrt_nonneg y]
        nlinarith [mul_le_mul_of_nonneg_left hy1 hx.le, mul_le_mul_of_nonneg_right (hxy.trans hy1) hy.le]
      have h3 : 2 - (Real.sqrt y + Real.sqrt x) / (x * y) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (mul_pos hx hy)]; exact h2
      have hprod : (Real.sqrt y - Real.sqrt x) * (2 - (Real.sqrt y + Real.sqrt x) / (x * y)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1 h3
      rw [← hdiff] at hprod
      dsimp only [f] at hprod; linarith only [hprod]
    have hinc : ∀ x y : ℝ, 1 ≤ x → x ≤ y → f x ≤ f y := by
      intro x y hx1 hxy
      dsimp only [f]
      have hx : 0 < x := by linarith
      have hy : 0 < y := by linarith
      have hsx : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
      have hsy : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hx1.trans hxy)
      have hdiff : f y - f x = (Real.sqrt y - Real.sqrt x) * (2 - (Real.sqrt y + Real.sqrt x) / (x * y)) := by
        dsimp only [f]
        have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
        have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
        field_simp [hx.ne', hy.ne']
        nlinarith only [hsqx, hsqy]
      have h1 : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)
      have h2 : Real.sqrt y + Real.sqrt x ≤ 2 * (x * y) := by
        have hsx_le : Real.sqrt x ≤ x := by
          have hsq := Real.mul_self_sqrt hx.le; nlinarith only [hsq, hsx]
        have hsy_le : Real.sqrt y ≤ y := by
          have hsq := Real.mul_self_sqrt hy.le; nlinarith only [hsq, hsy]
        nlinarith only [hsx_le, hsy_le, hx1, hxy]
      have h3 : 0 ≤ 2 - (Real.sqrt y + Real.sqrt x) / (x * y) := by
        rw [sub_nonneg, div_le_iff₀ (mul_pos hx hy)]; exact h2
      have hprod : 0 ≤ (Real.sqrt y - Real.sqrt x) * (2 - (Real.sqrt y + Real.sqrt x) / (x * y)) :=
        mul_nonneg h1 h3
      rw [← hdiff] at hprod
      dsimp only [f] at hprod; linarith only [hprod]
    by_cases hρ1 : ρ ≤ 1
    · exact hdec (rhoEll ℓ) ρ hρ_pos hlo hρ1
    · push_neg at hρ1
      rw [hpart2]
      exact hinc ρ ((ℓ : ℝ) * rhoEll ℓ) hρ1.le hhi
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Numerical bound over `F_2`: `cEllStar 2 < 2.142755`. -/
theorem cEllStar_two_lt : cEllStar 2 < 2.142755 := by
  unfold cEllStar
  -- Cube both sides!
  -- (cEllStar 2)^3 = (2/3) * (3 + √2)^3 / (√2 + 1)^2 < (2.142755)^3
  have hs2_lo : (1.414213 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (1.414214 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos_lhs : 0 ≤ (4 / (3 * (2 : ℝ))) ^ ((1 : ℝ) / 3) *
      ((2 : ℝ) + Real.sqrt 2 + 1) / (Real.sqrt 2 + 1) ^ ((2 : ℝ) / 3) := by positivity
  have hcube : ((4 / (3 * (2 : ℝ))) ^ ((1 : ℝ) / 3) *
      ((2 : ℝ) + Real.sqrt 2 + 1) / (Real.sqrt 2 + 1) ^ ((2 : ℝ) / 3)) ^ 3 < (2.142755 : ℝ) ^ 3 := by
    rw [div_pow, mul_pow]
    have hp1 : ((4 / (3 * (2 : ℝ))) ^ ((1 : ℝ) / 3)) ^ 3 = 2 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hp2 : ((Real.sqrt 2 + 1) ^ ((2 : ℝ) / 3)) ^ 3 = (Real.sqrt 2 + 1) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hp1, hp2, div_lt_iff₀ (by positivity)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    -- (2/3) * (3 + √2)^3 = (2/3) * (45 + 29 √2) and (√2 + 1)^2 = 3 + 2 √2
    have hnum : (2 / 3 : ℝ) * ((2 : ℝ) + Real.sqrt 2 + 1) ^ 3 = (90 + 58 * Real.sqrt 2) / 3 := by
      have : ((2 : ℝ) + Real.sqrt 2 + 1) ^ 3 = 27 + 27 * Real.sqrt 2 + 9 * Real.sqrt 2 ^ 2 + Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      rw [this, hsq2]; ring
    have hden : (Real.sqrt 2 + 1) ^ 2 = 3 + 2 * Real.sqrt 2 := by
      have : (Real.sqrt 2 + 1) ^ 2 = Real.sqrt 2 ^ 2 + 2 * Real.sqrt 2 + 1 := by ring
      rw [this, hsq2]; ring
    rw [hnum, hden]
    nlinarith [hs2_lo, hs2_hi]
  by_contra hc
  push_neg at hc
  have h1 : (2.142755 : ℝ) ^ 3 ≤ ((4 / (3 * (2 : ℝ))) ^ ((1 : ℝ) / 3) *
      ((2 : ℝ) + Real.sqrt 2 + 1) / (Real.sqrt 2 + 1) ^ ((2 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by simpa using hc) 3
  linarith

/-- The outward-rounded upper bound for the sharp subsequence constant. -/
theorem sharp_gap_constant_lt :
    (3 : ℝ) ^ ((2 : ℝ) / 3) < 2.080084 := by
  have hcube : ((3 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra! h
  have hpow := pow_le_pow_left₀ (by norm_num : 0 ≤ (2.080084 : ℝ)) h 3
  rw [hcube] at hpow
  norm_num at hpow

/-! ## Appendix C-A: Cesàro Box Fixed-Point Theorem for Affine Self-Maps -/

/-- **Cesàro box fixed point (Appendix C-A)**: If `B = ∏_i [l_i, u_i]` is a nonempty
compact box in `Fin n → ℝ` and `f(x) = M *ᵥ x + b` is an affine map with `f(B) ⊆ B`,
then `f` has a fixed point `x* ∈ B` (`f x* = x*`). -/
theorem affine_box_fixed_point {n : ℕ} (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hself : ∀ x : Fin n → ℝ, (∀ i, l i ≤ x i ∧ x i ≤ u i) →
      ∀ i, l i ≤ (M.mulVec x + b) i ∧ (M.mulVec x + b) i ≤ u i) :
    ∃ x : Fin n → ℝ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ M.mulVec x + b = x := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x => M.mulVec x + b
  let B : Set (Fin n → ℝ) := Set.pi Set.univ (fun i => Set.Icc (l i) (u i))
  have hB_compact : IsCompact B := isCompact_univ_pi fun i => isCompact_Icc
  have hmem_B : ∀ x, x ∈ B ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := fun x => by
    simp [B, Pi.le_def, forall_and]
  have hf_B : ∀ x ∈ B, f x ∈ B := fun x hx => (hmem_B _).mpr (hself x ((hmem_B x).mp hx))
  -- Iterates x_k = f^[k] l ∈ B
  let x_seq : ℕ → (Fin n → ℝ) := fun k => f^[k] l
  have hx_mem : ∀ k, x_seq k ∈ B := by
    intro k
    induction k with
    | zero => exact (hmem_B l).mpr fun i => ⟨le_rfl, hlu i⟩
    | succ k ih =>
      show f^[k + 1] l ∈ B
      rw [Function.iterate_succ_apply']
      exact hf_B _ ih
  -- Cesàro averages y_N = (1 / (N + 1)) * ∑_{k=0}^N x_k ∈ B
  let y_seq : ℕ → (Fin n → ℝ) := fun N i =>
    (∑ k ∈ Finset.range (N + 1), x_seq k i) / ((N : ℝ) + 1)
  have hy_mem : ∀ N, y_seq N ∈ B := by
    intro N
    rw [hmem_B]; intro i
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    dsimp only [y_seq]
    constructor
    · rw [le_div_iff₀ hNpos]
      calc l i * ((N : ℝ) + 1) = ∑ _k ∈ Finset.range (N + 1), l i := by simp [mul_comm]
        _ ≤ ∑ k ∈ Finset.range (N + 1), x_seq k i :=
            Finset.sum_le_sum fun k _ => ((hmem_B _).mp (hx_mem k) i).1
    · rw [div_le_iff₀ hNpos]
      calc ∑ k ∈ Finset.range (N + 1), x_seq k i
          ≤ ∑ _k ∈ Finset.range (N + 1), u i :=
            Finset.sum_le_sum fun k _ => ((hmem_B _).mp (hx_mem k) i).2
        _ = u i * ((N : ℝ) + 1) := by simp [mul_comm]
  -- Affinity: f(y_N) - y_N = (x_{N+1} - x_0) / (N + 1)
  have hcesaro_diff : ∀ N i, f (y_seq N) i - y_seq N i =
      (x_seq (N + 1) i - x_seq 0 i) / ((N : ℝ) + 1) := by
    intro N i
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlin : f (y_seq N) i = (∑ k ∈ Finset.range (N + 1), f (x_seq k) i) / ((N : ℝ) + 1) := by
      dsimp only [f, y_seq, Pi.add_apply, Matrix.mulVec, dotProduct]
      simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_comm, Finset.sum_add_distrib]
      have hb_sum : ∑ _k ∈ Finset.range (N + 1), b i = ((N : ℝ) + 1) * b i := by simp
      rw [hb_sum, add_div, mul_div_cancel_left₀ _ hNpos.ne']
    rw [hlin]
    dsimp only [y_seq]
    rw [← sub_div]
    congr 1
    have hshift : ∀ k, f (x_seq k) i = x_seq (k + 1) i := fun k => by
      dsimp only [x_seq]; rw [Function.iterate_succ_apply']
    simp_rw [hshift]
    -- Telescoping sum: ∑_{k=0}^N x_{k+1} - ∑_{k=0}^N x_k = x_{N+1} - x_0
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub (fun k => x_seq k i) (N + 1)
  -- By compactness of B, extract a convergent subsequence y_{φ k} → x* ∈ B
  obtain ⟨x_star, hx_star_B, φ, hφ_mono, hφ_lim⟩ := hB_compact.tendsto_subseq hy_mem
  have hf_cont : Continuous f := by
    refine Continuous.add ?_ continuous_const
    refine continuous_pi fun i => ?_
    have hsum_cont : ∀ s : Finset (Fin n), Continuous (fun x : Fin n → ℝ => ∑ j ∈ s, M i j * x j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_const.mul (continuous_apply a)).add ih
    exact hsum_cont Finset.univ
  have hf_lim : Filter.Tendsto (fun k => f (y_seq (φ k)) - y_seq (φ k)) Filter.atTop (nhds (f x_star - x_star)) :=
    (hf_cont.continuousAt.tendsto.comp hφ_lim).sub hφ_lim
  -- Also f(y_{φ k}) - y_{φ k} → 0 coordinatewise!
  have hzero_lim : Filter.Tendsto (fun k => f (y_seq (φ k)) - y_seq (φ k)) Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hbound : ∀ k, |(f (y_seq (φ k)) - y_seq (φ k)) i| ≤ (u i - l i) / ((φ k : ℝ) + 1) := by
      intro k
      change |f (y_seq (φ k)) i - y_seq (φ k) i| ≤ _
      rw [hcesaro_diff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := (hmem_B _).mp (hx_mem (φ k + 1)) i
      have h2 := (hmem_B _).mp (hx_mem 0) i
      rw [abs_le]; constructor <;> linarith
    have hlim_rhs : Filter.Tendsto (fun k => (u i - l i) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    exact squeeze_zero_norm hbound hlim_rhs
  have heq : f x_star - x_star = 0 := tendsto_nhds_unique hf_lim hzero_lim
  exact ⟨x_star, (hmem_B x_star).mp hx_star_B, sub_eq_zero.mp heq⟩

/-! ## Theorem 3(a): Explicit All-`N` `3^{2/3}` Lovász–Shannon Gap -/

private lemma choose_one_le_choose (r k : ℕ) (hk : 1 ≤ k) (hr : 2 * k ≤ r) :
    Nat.choose r 1 ≤ Nat.choose r k := by
  induction k with
  | zero => omega
  | succ k' ih =>
    rcases eq_or_lt_of_le hk with h1 | hgt
    · have : k' = 0 := by omega
      subst this; exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 : Nat.choose r k' ≤ Nat.choose r (k' + 1) := by
        have hrel := Nat.choose_succ_right_eq r k'
        have hle : k' + 1 ≤ r - k' := by omega
        have hmul : Nat.choose r k' * (k' + 1) ≤ Nat.choose r (k' + 1) * (k' + 1) := by
          rw [hrel]; exact Nat.mul_le_mul_left _ hle
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      exact h1.trans h2

set_option maxHeartbeats 1600000 in
/-- **Theorem 3(a) (`thm:explicit-gaps` part a)**: For every `ε > 0`, for all sufficiently
large `N`, there exist a prime `p`, `r ≥ 2 * (p^2 - 1)`, and an `N`-vertex induced subgraph
`H = G(r, p^2 - 1, p)[W]` with
`ϑ(Hᶜ) * Θ(H) ≤ ϑ(Hᶜ) * minrank_{F_p}(H) ≤ exp((3^{2/3} + ε) * T_3(N))`. -/
theorem explicit_gap_all_N
    (hJSDP : JohnsonSchemeSDP) (hHA : HaemersAlonBounds) (hPNT : PNTPrimeChoice) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (p r : ℕ) (_ : Fact (Nat.Prime p)) (W : Finset (JohnsonVertex r (p ^ 2 - 1))),
        2 * (p ^ 2 - 1) ≤ r ∧ W.card = N ∧
        let H := inducedSubgraph (modIntGraph r (p ^ 2 - 1) p) W
        lovaszTheta Hᶜ * shannonCapacity H ≤ lovaszTheta Hᶜ * (minrank (ZMod p) H : ℝ) ∧
        lovaszTheta Hᶜ * (minrank (ZMod p) H : ℝ) ≤
          Real.exp (((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 N) := by
  intro ε hε
  -- Pick η ∈ (0, 1/10) small enough that (1 + η)^2 * 3^(2/3) + 2*η < 3^(2/3) + ε
  set η : ℝ := min (ε / 100) (1 / 100)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le : η ≤ 1 / 100 := min_le_right _ _
  obtain ⟨x₀, hx₀⟩ := hPNT.exists_prime_near η hη_pos
  -- Choose S₀ large enough that x = (3 S / ln S)^(1/3) ≥ max x₀ 100, r ≥ 64 k^9, and all error terms ≤ η
  have hlim_x : Filter.Tendsto (fun S : ℝ => (3 * S / Real.log S) ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun S : ℝ => S / Real.log S) Filter.atTop Filter.atTop := by
      have h0 : Filter.Tendsto (fun S : ℝ => Real.log S / S) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      rw [Filter.tendsto_atTop]
      intro M
      have hpos : 0 < 1 / max M 1 := by positivity
      filter_upwards [h0.eventually (gt_mem_nhds hpos), Filter.eventually_gt_atTop (1 : ℝ)] with S hS hS1
      have hlog_pos : 0 < Real.log S := Real.log_pos hS1
      have hS_pos : 0 < S := by linarith
      rw [div_lt_div_iff₀ hS_pos (by positivity), one_mul] at hS
      have hle : max M 1 ≤ S / Real.log S := (le_div_iff₀ hlog_pos).mpr (by linarith)
      exact (le_max_left M 1).trans hle
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (by simpa [← mul_div_assoc] using Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) h1)
  have hlim_ll : Filter.Tendsto (fun S : ℝ => (Real.log (Real.log S) + 20) / Real.log S) Filter.atTop (nhds 0) := by
    have hll : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h20 : Filter.Tendsto (fun x : ℝ => (20 : ℝ) / x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hsum : Filter.Tendsto (fun x : ℝ => (Real.log x + 20) / x) Filter.atTop (nhds (0 + 0)) := by
      simpa [add_div] using hll.add h20
    rw [add_zero] at hsum
    exact hsum.comp Real.tendsto_log_atTop
  have hlim_ratio : Filter.Tendsto (fun S : ℝ => Real.log S / (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun S : ℝ => (Real.log S / S) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
      have hcont : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) :=
        continuous_id.rpow_const fun _ => Or.inr (by norm_num)
      have h := hcont.continuousAt.tendsto.comp
        (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
          Filter.Tendsto (fun S : ℝ => Real.log S / S) Filter.atTop (nhds 0))
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] using h
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with S hS
    have hlog_pos : 0 < Real.log S := Real.log_pos hS
    have hS_pos : 0 < S := by linarith
    rw [Real.div_rpow hlog_pos.le hS_pos.le]
    have hl : Real.log S = (Real.log S) ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    conv_rhs => arg 1; rw [hl]
    field_simp [(Real.rpow_pos_of_pos hlog_pos _).ne', (Real.rpow_pos_of_pos hS_pos _).ne']
  have hev : ∀ᶠ S : ℝ in Filter.atTop,
      Real.exp 20 ≤ S ∧
      max (max x₀ 100) (4 / η) ≤ (3 * S / Real.log S) ^ ((1 : ℝ) / 3) ∧
      (Real.log (Real.log S) + 20) / Real.log S ≤ η ∧
      100 * Real.log S ≤ (1 / 4) * S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
    have h1 := Filter.eventually_ge_atTop (Real.exp 20)
    have h2 := hlim_x.eventually_ge_atTop (max (max x₀ 100) (4 / η))
    have h3 : ∀ᶠ S : ℝ in Filter.atTop, (Real.log (Real.log S) + 20) / Real.log S ≤ η := by
      filter_upwards [hlim_ll.eventually (gt_mem_nhds hη_pos)] with S hS using hS.le
    have h4 : ∀ᶠ S : ℝ in Filter.atTop,
        100 * Real.log S ≤ (1 / 4) * S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
      filter_upwards [hlim_ratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 400)),
        Filter.eventually_gt_atTop (1 : ℝ)] with S hS hS1
      have hpos : 0 < S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) :=
        mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (Real.log_pos hS1) _)
      rw [div_lt_iff₀ hpos] at hS
      linarith
    filter_upwards [h1, h2, h3, h4] with S h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  refine ⟨Nat.ceil (Real.exp (max S₀ 100)) + 1, fun N hN => ?_⟩
  set S := Real.log (N : ℝ)
  have hS_ge : max S₀ 100 ≤ S := by
    have h1 : Real.exp (max S₀ 100) ≤ (N : ℝ) := by
      have h2 : (Nat.ceil (Real.exp (max S₀ 100)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ N)
      exact (Nat.le_ceil _).trans h2
    calc max S₀ 100 = Real.log (Real.exp (max S₀ 100)) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  obtain ⟨hS_exp20, hx_ge, hll_le, hr_big⟩ := hS₀ S ((le_max_left _ _).trans hS_ge)
  have hS_pos : 0 < S := by linarith [(le_max_right S₀ 100).trans hS_ge]
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith [(le_max_right S₀ 100).trans hS_ge])
  have hT3_pos : 0 < T3 N := mul_pos (Real.rpow_pos_of_pos hS_pos _) (Real.rpow_pos_of_pos hlogS_pos _)
  set x := (3 * S / Real.log S) ^ ((1 : ℝ) / 3)
  have hx_pos : 0 < x := by positivity
  obtain ⟨p, hp_prime, hp_lo, hp_hi⟩ := hx₀ x ((le_max_left _ _).trans ((le_max_left _ _).trans hx_ge))
  have hp_ge50 : 50 ≤ p := by
    have h1 : (50 : ℝ) ≤ (1 - η) * x := by
      have hx100 : (100 : ℝ) ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx_ge)
      nlinarith only [hx100, hη_le]
    exact_mod_cast (h1.trans hp_lo)
  have hp2 : 2 ≤ p := by omega
  set m := p - 1
  set k := p ^ 2 - 1
  have hk_eq : k = (m + 1) * p - 1 := by dsimp only [k, m]; rw [Nat.sub_add_cancel (by omega), sq]
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ k := by
    dsimp only [k]; have : 2 * 2 ≤ p * p := Nat.mul_le_mul hp2 hp2; rw [sq]; omega
  -- Choose minimal r ≥ 2 * k with choose r k ≥ N
  have hex_r : ∃ r : ℕ, 2 * k ≤ r ∧ N ≤ Nat.choose r k := by
    refine ⟨max (2 * k) (N + k), le_max_left _ _, ?_⟩
    have hle : N ≤ max (2 * k) (N + k) := le_trans (Nat.le_add_right N k) (le_max_right _ _)
    have h1 : max (2 * k) (N + k) ≤ Nat.choose (max (2 * k) (N + k)) 1 := by simp
    -- Since k ≥ 1 and max(2k, N+k) ≥ 2k, choose r k ≥ choose r 1 = r ≥ N!
    have hmono : Nat.choose (max (2 * k) (N + k)) 1 ≤ Nat.choose (max (2 * k) (N + k)) k :=
      choose_one_le_choose (max (2 * k) (N + k)) k hk1 (le_max_left _ _)
    omega
  set r := Nat.find hex_r
  have hr_spec : 2 * k ≤ r ∧ N ≤ Nat.choose r k := Nat.find_spec hex_r
  have hr_2k : 2 * k ≤ r := hr_spec.1
  have hN_le_ch : N ≤ Nat.choose r k := hr_spec.2
  -- Show choose r k ≤ 2 * N (by minimality of r, or if r = 2k then choose (2k) k ≤ 4^k < N)
  have hch_le_2N : (Nat.choose r k : ℝ) ≤ 2 * (N : ℝ) := by
    by_cases hr_eq : r = 2 * k
    · -- Wait: if r = 2k, choose (2k) k ≤ 4^k, whereas N = exp(S) >> 4^k!
      -- Even simpler: if r > 2k, choose (r-1) k < N, so choose r k = (r/(r-k)) choose (r-1) k ≤ 2 * choose (r-1) k ≤ 2N!
      -- Let's check whether r = 2k is possible: k < p^2 ≤ 2 * (3S/ln S)^(2/3) << S / ln 4, so 4^k < exp(S) = N!
      exfalso
      have h4k : (Nat.choose (2 * k) k : ℝ) ≤ (4 : ℝ) ^ k := by
        have h1 : Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow (2 * k) k
        have h2 : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
        exact_mod_cast (h2 ▸ h1)
      have hlog4k : (k : ℝ) * Real.log 4 < S := by
        have hk_le : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (Nat.sub_le (p ^ 2) 1)
        have hp_le2x : (p : ℝ) ≤ 2 * x := by nlinarith only [hp_hi, hη_le, hx_pos]
        have hx2 : x ^ 2 = (3 * S / Real.log S) ^ ((2 : ℝ) / 3) := by
          dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have h1 : (p : ℝ) ^ 2 ≤ 4 * (3 * S / Real.log S) ^ ((2 : ℝ) / 3) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le2x 2
          rw [mul_pow, hx2] at this; linarith
        have hlog4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
        -- 8 * (3 S / ln S)^(2/3) < S since S^(1/3) * (ln S)^(2/3) ≥ 400 * ln S ≥ 8000!
        have h3S : (3 * S / Real.log S) ^ ((2 : ℝ) / 3) ≤ 3 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by
          rw [Real.div_rpow (by positivity) hlogS_pos.le, Real.mul_rpow (by norm_num) hS_pos.le]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        have hS_split : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
        have h24 : 24 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) < S := by
          rw [div_lt_iff₀ (Real.rpow_pos_of_pos hlogS_pos _)]
          have h20 : (20 : ℝ) ≤ Real.log S := by
            calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
              _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
          have hbig : 24 < S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by linarith only [h20, hr_big]
          have hS23_pos : 0 < S ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hS_pos ((2 : ℝ) / 3)
          calc 24 * S ^ ((2 : ℝ) / 3)
              < (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3)) * S ^ ((2 : ℝ) / 3) :=
                mul_lt_mul_of_pos_right hbig hS23_pos
            _ = (S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3)) * (Real.log S) ^ ((2 : ℝ) / 3) := by ring
            _ = S * (Real.log S) ^ ((2 : ℝ) / 3) := by rw [← hS_split]
        have h4 : (k : ℝ) * Real.log 4 ≤ 24 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by
          have hk3 : (k : ℝ) ≤ 12 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by
            have := mul_le_mul_of_nonneg_left h3S (by norm_num : (0 : ℝ) ≤ 4)
            linarith only [hk_le, h1, this, show 4 * (3 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3)) =
              12 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) by ring]
          have hmul := mul_le_mul hk3 hlog4 (Real.log_nonneg (by norm_num)) (by positivity)
          linarith only [hmul, show 12 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) * 2 =
            24 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) by ring]
        linarith only [h4, h24]
      have hlt : (Nat.choose (2 * k) k : ℝ) < (N : ℝ) := by
        have h1 : (4 : ℝ) ^ k < Real.exp S := by
          rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 4) k), Real.log_pow]
          exact Real.exp_lt_exp.mpr hlog4k
        rw [Real.exp_log (by exact_mod_cast (by omega : 0 < N))] at h1
        exact h4k.trans_lt h1
      rw [hr_eq] at hN_le_ch
      have : (N : ℝ) ≤ (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hN_le_ch
      linarith
    · have hr_gt : 2 * k < r := lt_of_le_of_ne hr_2k (Ne.symm hr_eq)
      have hmin := Nat.find_min hex_r (show r - 1 < r by omega)
      push_neg at hmin
      have hprev : Nat.choose (r - 1) k < N := hmin (by omega)
      -- choose r k * (r - k) = r * choose (r - 1) k, and r ≤ 2 * (r - k) since r ≥ 2k!
      have hstep : Nat.choose r k * (r - k) = r * Nat.choose (r - 1) k := by
        have h1 : Nat.choose r k = Nat.choose r (r - k) := (Nat.choose_symm (by omega)).symm
        have h2 : Nat.choose (r - 1) k = Nat.choose (r - 1) (r - 1 - k) := (Nat.choose_symm (by omega)).symm
        rw [h1, h2]
        have hr_eq' : (r - 1) + 1 = r := by omega
        have hrk_eq : (r - 1 - k) + 1 = r - k := by omega
        have hadd := Nat.add_one_mul_choose_eq (r - 1) (r - 1 - k)
        rw [hr_eq', hrk_eq] at hadd; linarith only [hadd]
      have h2le : Nat.choose r k ≤ 2 * Nat.choose (r - 1) k := by
        have hrle : r ≤ 2 * (r - k) := by omega
        have hmul : Nat.choose r k * (r - k) ≤ (2 * Nat.choose (r - 1) k) * (r - k) := by
          rw [hstep]
          calc r * Nat.choose (r - 1) k ≤ (2 * (r - k)) * Nat.choose (r - 1) k := Nat.mul_le_mul_right _ hrle
            _ = (2 * Nat.choose (r - 1) k) * (r - k) := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have : Nat.choose r k ≤ 2 * N := by omega
      exact_mod_cast this
  -- Deduce ln r bounds: S / k ≤ ln r + ln e and ln r ≤ (S + ln 2) / k + ln k
  have hlogr_hi : Real.log (r : ℝ) ≤ (S + Real.log 2) / (k : ℝ) + Real.log (k : ℝ) := by
    have h1 := pow_div_le_choose r k hk1 (by omega)
    have h2 : ((r : ℝ) / (k : ℝ)) ^ k ≤ 2 * (N : ℝ) := h1.trans hch_le_2N
    have h3 := Real.log_le_log (pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hk1)) k) h2
    rw [Real.log_pow, Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr hk1).ne',
      Real.log_mul (by norm_num) (Nat.cast_pos.mpr (by omega : 0 < N)).ne'] at h3
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    rw [← sub_le_iff_le_add, le_div_iff₀ hk_pos]
    linarith
  have hlogr_lo : S / (k : ℝ) - 1 ≤ Real.log (r : ℝ) := by
    have h1 := choose_le_exp_mul_div_pow r k hk1 (by omega)
    have hN_le_chR : (N : ℝ) ≤ (Nat.choose r k : ℝ) := by exact_mod_cast hN_le_ch
    have h2 : (N : ℝ) ≤ (Real.exp 1 * (r : ℝ) / (k : ℝ)) ^ k := hN_le_chR.trans h1
    have h3 := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < N)) h2
    rw [Real.log_pow, Real.log_div (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))).ne' (Nat.cast_pos.mpr hk1).ne',
      Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr (by omega)).ne', Real.log_exp] at h3
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
    nlinarith only [h3, hk_pos, hlogk_nn]
  -- Deduce r ≥ 64 * k^9 so Theorem 2 applies!
  have hr_64k9 : 64 * k ^ 9 ≤ r := by
    have hlog_lhs : Real.log (64 * (k : ℝ) ^ 9) ≤ Real.log (r : ℝ) := by
      have hk_le_S : (k : ℝ) ≤ S := by
        have hp_le : (p : ℝ) ≤ 2 * x := by nlinarith only [hp_hi, hη_le, hx_pos]
        have hx2 : x ^ 2 = (3 * S / Real.log S) ^ ((2 : ℝ) / 3) := by
          dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have h1 : (k : ℝ) ≤ 4 * (3 * S / Real.log S) ^ ((2 : ℝ) / 3) := by
          have hk_p2 : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (Nat.sub_le (p ^ 2) 1)
          have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
          rw [mul_pow, hx2] at this; linarith only [hk_p2, this]
        have h3S : (3 * S / Real.log S) ^ ((2 : ℝ) / 3) ≤ 3 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by
          rw [Real.div_rpow (by positivity) hlogS_pos.le, Real.mul_rpow (by norm_num) hS_pos.le]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        have hS_split : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
        have h12 : 12 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) ≤ S := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hlogS_pos _)]
          have h20 : (20 : ℝ) ≤ Real.log S := by
            calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
              _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
          have hbig : 12 ≤ S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by linarith only [h20, hr_big]
          have hS23_pos : 0 < S ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hS_pos ((2 : ℝ) / 3)
          calc 12 * S ^ ((2 : ℝ) / 3)
              ≤ (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3)) * S ^ ((2 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_right hbig hS23_pos.le
            _ = (S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3)) * (Real.log S) ^ ((2 : ℝ) / 3) := by ring
            _ = S * (Real.log S) ^ ((2 : ℝ) / 3) := by rw [← hS_split]
        have := mul_le_mul_of_nonneg_left h3S (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [h1, this, h12, show 4 * (3 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3)) =
          12 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) by ring]
      have hlog64 : Real.log (64 * (k : ℝ) ^ 9) ≤ 10 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have h64 : Real.log 64 ≤ Real.log S := Real.log_le_log (by norm_num) (by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h64e : (64 : ℝ) ≤ Real.exp 20 := by
            calc (64 : ℝ) = 2 ^ 6 := by norm_num
              _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2e 6
              _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ Real.exp 20 := Real.exp_le_exp.mpr (by norm_num)
          linarith only [h64e, hS_exp20])
        have hlk : Real.log (k : ℝ) ≤ Real.log S := Real.log_le_log (Nat.cast_pos.mpr hk1) hk_le_S
        push_cast; linarith only [h64, hlk]
      -- And S / k ≥ (1/4) * S^(1/3) * (log S)^(2/3) / 3 ≥ 11 * log S + 1!
      have hSk_ge : 10 * Real.log S + 1 ≤ S / (k : ℝ) := by
        have hk_le : (k : ℝ) ≤ 4 * (3 * S / Real.log S) ^ ((2 : ℝ) / 3) := by
          have hk_p2 : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (Nat.sub_le (p ^ 2) 1)
          have hp_le : (p : ℝ) ≤ 2 * x := by nlinarith only [hp_hi, hη_le, hx_pos]
          have hx2 : x ^ 2 = (3 * S / Real.log S) ^ ((2 : ℝ) / 3) := by
            dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
          rw [mul_pow, hx2] at this; linarith only [hk_p2, this]
        have h3S : (3 * S / Real.log S) ^ ((2 : ℝ) / 3) ≤ 3 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by
          rw [Real.div_rpow (by positivity) hlogS_pos.le, Real.mul_rpow (by norm_num) hS_pos.le]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        have hk_le12 : (k : ℝ) ≤ 12 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by
          have := mul_le_mul_of_nonneg_left h3S (by norm_num : (0 : ℝ) ≤ 4)
          linarith only [hk_le, this, show 4 * (3 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3)) =
            12 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) by ring]
        have hS_split : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
        rw [le_div_iff₀ (Nat.cast_pos.mpr hk1)]
        have h1 : (10 * Real.log S + 1) * (k : ℝ) ≤
            (10 * Real.log S + 1) * (12 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hk_le12 (by positivity)
        refine h1.trans ?_
        rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hlogS_pos _)]
        have h20 : (20 : ℝ) ≤ Real.log S := by
          calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
            _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
        have hle_rhs : (10 * Real.log S + 1) * 12 ≤ S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
          linarith only [h20, hr_big]
        calc (10 * Real.log S + 1) * (12 * S ^ ((2 : ℝ) / 3))
            = ((10 * Real.log S + 1) * 12) * S ^ ((2 : ℝ) / 3) := by ring
          _ ≤ (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3)) * S ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hle_rhs (by positivity)
          _ = (S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3)) * (Real.log S) ^ ((2 : ℝ) / 3) := by ring
          _ = S * (Real.log S) ^ ((2 : ℝ) / 3) := by rw [← hS_split]
      linarith
    have hR : 64 * (k : ℝ) ^ 9 ≤ (r : ℝ) := by
      calc 64 * (k : ℝ) ^ 9 = Real.exp (Real.log (64 * (k : ℝ) ^ 9)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log (r : ℝ)) := Real.exp_le_exp.mpr hlog_lhs
        _ = (r : ℝ) := Real.exp_log (Nat.cast_pos.mpr (by omega))
    exact_mod_cast hR
  -- Pick any N-element subset W of JohnsonVertex r k
  have hN_le_univ : N ≤ (Finset.univ : Finset (JohnsonVertex r k)).card := by
    rw [Finset.card_univ, card_johnsonVertex]; exact hN_le_ch
  obtain ⟨W, -, hW_card⟩ := Finset.exists_subset_card_eq hN_le_univ
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  refine ⟨p, r, ⟨hp_prime⟩, W, hr_2k, hW_card, ?_, ?_⟩
  · -- ϑ(Hᶜ) * Θ(H) ≤ ϑ(Hᶜ) * minrank_{F_p}(H)
    have hth_nn : 0 ≤ lovaszTheta (inducedSubgraph (modIntGraph r k p) W)ᶜ := by
      have : Nonempty { v : JohnsonVertex r k // v ∈ W } := ⟨⟨hW_ne.choose, hW_ne.choose_spec⟩⟩
      exact le_trans (by exact_mod_cast Nat.zero_le _) (indepNumber_le_lovaszTheta _)
    exact mul_le_mul_of_nonneg_left (hHA.shannon_le_minrank (ZMod p) _) hth_nn
  · -- Upper bound ϑ(Hᶜ) * minrank_{F_p}(H) ≤ exp((3^(2/3) + ε) * T3 N)
    -- 1. minrank_{F_p}(H) ≤ minrank_{F_p}(G) ≤ choose r (p - 1) ≤ (e * r / (p - 1))^(p - 1)
    have hmin_le : (minrank (ZMod p) (inducedSubgraph (modIntGraph r k p) W) : ℝ) ≤ (Nat.choose r (p - 1) : ℝ) := by
      have h1 := hHA.minrank_induced_le (ZMod p) (modIntGraph r k p) W
      have hp_le_k : p ≤ k := by
        dsimp only [k]; have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2; rw [sq]; omega
      have h2 := hHA.binomial_fitting_minrank_le r k p (p - 1) (ZMod p) (by omega) hr_2k
        (fun t htk hlt hndvd => by
          have hluc := lucas_prime_power_congruence p 1 t le_rfl
          simp only [pow_one] at hluc
          rw [hluc]
          have hmod_ne : t % p ≠ p - 1 := by
            intro heq
            have hk_mod : k % p = p - 1 := by
              dsimp only [k]
              have h1' : p ^ 2 - 1 = (p - 1) * p + (p - 1) := by
                rw [Nat.sub_mul, one_mul, sq]
                have : p ≤ p * p := by nlinarith
                omega
              rw [h1', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hdvd : p ∣ (k - t) := by
              have h1' : t % p = k % p := by rw [heq, hk_mod]
              exact (Nat.modEq_iff_dvd' htk).mp h1'
            exact hndvd hdvd
          simp [hmod_ne])
        (by
          have hluc := lucas_prime_power_congruence p 1 k le_rfl
          simp only [pow_one] at hluc
          rw [hluc]
          have hk_mod : k % p = p - 1 := by
            dsimp only [k]
            have h1' : p ^ 2 - 1 = (p - 1) * p + (p - 1) := by
              rw [Nat.sub_mul, one_mul, sq]
              have : p ≤ p * p := by nlinarith
              omega
            rw [h1', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          simp [hk_mod])
      exact_mod_cast h1.trans h2
    -- 2. ϑ(Hᶜ) ≤ ϑ(Gᶜ) ≤ 2 * ckp m p * r^m (by Theorem 2)
    have hth_le : lovaszTheta (inducedSubgraph (modIntGraph r k p) W)ᶜ ≤
        2 * ckp m p * (r : ℝ) ^ m := by
      have hmono : lovaszTheta (inducedSubgraph (modIntGraph r k p) W)ᶜ ≤
          lovaszTheta (modIntGraph r k p)ᶜ := by
        have heq : (inducedSubgraph (modIntGraph r k p) W)ᶜ = inducedSubgraph (modIntGraph r k p)ᶜ W := by
          ext u v; simp only [inducedSubgraph, SimpleGraph.compl_adj, ne_eq, Subtype.ext_iff]
        rw [heq]
        exact lovaszTheta_inducedSubgraph_le _ W hW_ne
      have hthm2 := exact_lovasz_theta_modIntGraph hJSDP r p m hp2 hm1 (hk_eq ▸ hr_64k9)
      rcases hthm2 with ⟨-, y, -, -, -, hhi⟩
      rw [← hk_eq] at hhi
      have h32 : 1 + 32 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 2 := by
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
        have h64 : 64 * (k : ℝ) ^ 9 ≤ (r : ℝ) := by exact_mod_cast hr_64k9
        have : 32 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; linarith
        linarith
      have hckp_nn : 0 ≤ ckp m p := by
        unfold ckp; exact div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      exact hmono.trans (hhi.trans (by
        calc (1 + 32 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m p * (r : ℝ) ^ m
            ≤ 2 * ckp m p * (r : ℝ) ^ m := by
              nlinarith [mul_nonneg hckp_nn (pow_nonneg (Nat.cast_nonneg (α := ℝ) r) m)]))
    -- 3. Combine logarithms:
    -- ϑ(Hᶜ) * minrank_{F_p}(H) ≤ 2 * ckp(m, p) * r^m * (e * r / (p - 1))^(p - 1)
    -- ≤ 2 * exp(m*p) * p^(m*(p-1)) * r^m * exp(p-1) * r^(p-1)
    -- ≤ exp(ln 2 + 2*p^2 + 2*p*ln r + p^2 * ln p)
    have hprod_le : lovaszTheta (inducedSubgraph (modIntGraph r k p) W)ᶜ *
        (minrank (ZMod p) (inducedSubgraph (modIntGraph r k p) W) : ℝ) ≤
        Real.exp (Real.log 2 + 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.log (r : ℝ) +
          (p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
      have hckp_bd := ckp_le_exp_mul_pow m p hm1 hp2
      have hch_bd := choose_le_exp_mul_div_pow r (p - 1) (by omega) (by
        have hp_le_k : p ≤ k := by dsimp only [k]; have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2; rw [sq]; omega
        omega)
      have hch_simp : (Nat.choose r (p - 1) : ℝ) ≤ Real.exp ((p : ℝ) - 1) * (r : ℝ) ^ (p - 1) := by
        refine hch_bd.trans ?_
        have h1 : Real.exp 1 * (r : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ Real.exp 1 * (r : ℝ) := by
          exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ p - 1))
        calc (Real.exp 1 * (r : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ (p - 1)
            ≤ (Real.exp 1 * (r : ℝ)) ^ (p - 1) := pow_le_pow_left₀ (by positivity) h1 _
          _ = (Real.exp 1) ^ (p - 1) * (r : ℝ) ^ (p - 1) := mul_pow _ _ _
          _ = Real.exp ((p : ℝ) - 1) * (r : ℝ) ^ (p - 1) := by
              rw [← Real.exp_nat_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ p)]; simp
      have hth_nn : 0 ≤ lovaszTheta (inducedSubgraph (modIntGraph r k p) W)ᶜ := by
        have : Nonempty { v : JohnsonVertex r k // v ∈ W } := ⟨⟨hW_ne.choose, hW_ne.choose_spec⟩⟩
        exact le_trans (by exact_mod_cast Nat.zero_le _) (indepNumber_le_lovaszTheta _)
      have hcomb : lovaszTheta (inducedSubgraph (modIntGraph r k p) W)ᶜ *
          (minrank (ZMod p) (inducedSubgraph (modIntGraph r k p) W) : ℝ) ≤
          2 * (Real.exp ((m : ℝ) * (p : ℝ)) * ((m : ℝ) + 1) ^ (m * (p - 1))) * (r : ℝ) ^ m *
            (Real.exp ((p : ℝ) - 1) * (r : ℝ) ^ (p - 1)) := by
        have h1 : lovaszTheta (inducedSubgraph (modIntGraph r k p) W)ᶜ ≤
            2 * (Real.exp ((m : ℝ) * (p : ℝ)) * ((m : ℝ) + 1) ^ (m * (p - 1))) * (r : ℝ) ^ m :=
          hth_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hckp_bd (by norm_num)) (by positivity))
        exact mul_le_mul h1 (hmin_le.trans hch_simp) (Nat.cast_nonneg _) (by positivity)
      refine hcomb.trans ?_
      have hm1_eq : (m : ℝ) + 1 = (p : ℝ) := by
        dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
      rw [hm1_eq]
      have h2_eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      have hp_pow : (p : ℝ) ^ (m * (p - 1)) = Real.exp (((m * (p - 1) : ℕ) : ℝ) * Real.log (p : ℝ)) := by
        rw [← Real.exp_log (pow_pos (Nat.cast_pos.mpr (by omega)) _), Real.log_pow]
      have hr_pow1 : (r : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (r : ℝ)) := by
        rw [← Real.exp_log (pow_pos (Nat.cast_pos.mpr (by omega)) _), Real.log_pow]
      have hr_pow2 : (r : ℝ) ^ (p - 1) = Real.exp (((p - 1 : ℕ) : ℝ) * Real.log (r : ℝ)) := by
        rw [← Real.exp_log (pow_pos (Nat.cast_pos.mpr (by omega)) _), Real.log_pow]
      conv_lhs => rw [h2_eq, hp_pow, hr_pow1]
      simp only [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hm_le_p : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.sub_le p 1)
      have hmp_le : ((m * (p - 1) : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : m * (p - 1) ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le p 1)
        exact_mod_cast this
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
      nlinarith
    refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
    -- Bound the exponent: ln 2 + 2 p^2 + 2 p ln r + p^2 ln p ≤ (3^(2/3) + ε) T3 N!
    -- Since x = (3 S / ln S)^(1/3):
    -- 2 p ln r ≤ 2 p * ((S + ln 2) / k + ln k)
    --   Note 2 p S / k = 2 p S / (p^2 - 1) = (2 / (1 - 1/p^2)) * (S / p) ≤ (2 / (1 - η)) * S / ((1 - η) x)
    --   And S / x = S / (3 S / ln S)^(1/3) = 3^(-1/3) * T3 N!
    -- p^2 ln p ≤ (1 + η)^2 x^2 * ((1/3) ln S + ln 3) = (1 + η)^2 * 3^(2/3) * (1/3) * T3 N + ... = (1 + η)^2 * 3^(-1/3) * T3 N + ...
    -- Sum of main terms: (2 / (1 - η)^2 + (1 + η)^2) * 3^(-1/3) * T3 N ≈ 3 * 3^(-1/3) * T3 N = 3^(2/3) * T3 N!
    have hSx : S / x = (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by
      dsimp only [x]; unfold T3
      rw [Real.div_rpow (by positivity) hlogS_pos.le, Real.mul_rpow (by norm_num) hS_pos.le,
        neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← div_eq_inv_mul]
      have hS_sp : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
      conv_lhs => arg 1; rw [hS_sp]
      field_simp [(Real.rpow_pos_of_pos hS_pos _).ne', (Real.rpow_pos_of_pos hlogS_pos _).ne',
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne']
      ring
    have hx2_logS : x ^ 2 * ((1 / 3 : ℝ) * Real.log S) = (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by
      dsimp only [x]; unfold T3
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.div_rpow (by positivity) hlogS_pos.le, Real.mul_rpow (by norm_num) hS_pos.le]
      have hl_sp : Real.log S = (Real.log S) ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hlogS_pos]; norm_num
      have h3_sp : (3 : ℝ) ^ ((2 : ℝ) / 3) = 3 * (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (3 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
      conv_lhs => arg 2; arg 2; rw [hl_sp]
      field_simp [(Real.rpow_pos_of_pos hlogS_pos _).ne']
      dsimp only [S]; rw [h3_sp]
    have h3m13_eq : 3 * (3 : ℝ) ^ (-(1 : ℝ) / 3) = (3 : ℝ) ^ ((2 : ℝ) / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (3 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
    -- Term 1: 2 * p * S / k ≤ (2 / (1 - 3 * η)) * (S / x)
    have hterm1 : 2 * (p : ℝ) * (S / (k : ℝ)) ≤ (2 / (1 - 3 * η)) * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by
      have hk_ge : (1 - η) * (p : ℝ) ^ 2 ≤ (k : ℝ) := by
        have hx4 : 4 / η ≤ x := (le_max_right _ _).trans hx_ge
        have hp_ge2η : 2 ≤ η * (p : ℝ) := by
          have : 4 ≤ η * x := (div_le_iff₀ hη_pos).mp hx4 |> fun h => by linarith only [h]
          nlinarith only [this, hp_lo, hη_le, hx_pos]
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        have hk_cast : (k : ℝ) = (p : ℝ) ^ 2 - 1 := by
          dsimp only [k]; rw [Nat.cast_sub (by have : 1 ≤ p * p := Nat.mul_pos (by omega) (by omega); rw [sq]; omega)]; simp
        rw [hk_cast]; nlinarith only [hp_ge2η, hp_ge1]
      have h1 : (p : ℝ) / (k : ℝ) ≤ 1 / ((1 - 3 * η) * x) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hk1) (mul_pos (by linarith only [hη_le]) hx_pos)]
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hcoef : (1 - 3 * η) ≤ (1 - η) * (1 - η) := by nlinarith only [hη_pos, hη_le]
        calc (p : ℝ) * ((1 - 3 * η) * x)
            ≤ (p : ℝ) * ((1 - η) * ((1 - η) * x)) :=
              mul_le_mul_of_nonneg_left (by nlinarith only [hcoef, hx_pos]) hp_pos.le
          _ ≤ (p : ℝ) * ((1 - η) * (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_lo (by linarith only [hη_le])) hp_pos.le
          _ = (1 - η) * (p : ℝ) ^ 2 := by ring
          _ ≤ (k : ℝ) := hk_ge
          _ = 1 * (k : ℝ) := (one_mul _).symm
      calc 2 * (p : ℝ) * (S / (k : ℝ)) = 2 * ((p : ℝ) / (k : ℝ)) * S := by ring
        _ ≤ 2 * (1 / ((1 - 3 * η) * x)) * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hS_pos.le
        _ = (2 / (1 - 3 * η)) * (S / x) := by field_simp [(by linarith only [hη_le] : 1 - 3 * η ≠ 0), hx_pos.ne']
        _ = (2 / (1 - 3 * η)) * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by rw [hSx]; ring
    -- Term 2: p^2 * ln p ≤ (1 + η)^2 * (1 + 3*η) * 3^(-1/3) * T3 N
    have hlogp_le : Real.log (p : ℝ) ≤ (1 / 3 + η) * Real.log S := by
      have hp_le : (p : ℝ) ≤ 2 * x := by nlinarith only [hp_hi, hη_le, hx_pos]
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hp_le
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      have hlogx : Real.log x = (1 / 3 : ℝ) * (Real.log 3 + Real.log S - Real.log (Real.log S)) := by
        dsimp only [x]
        rw [Real.log_rpow (by positivity), Real.log_div (by positivity) hlogS_pos.ne',
          Real.log_mul (by norm_num) hS_pos.ne']
      rw [hlogx] at hlog
      have hln23 : Real.log 2 + (1 / 3 : ℝ) * Real.log 3 ≤ 20 := by
        have h1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have h2 : Real.log 3 ≤ 2 := by
          have : (3 : ℝ) ≤ Real.exp 2 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
              _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
        linarith
      have hll_nn : 0 ≤ Real.log (Real.log S) := Real.log_nonneg (by
        have : (20 : ℝ) ≤ Real.log S := by
          calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
            _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
        linarith)
      have h20_le : (20 : ℝ) ≤ η * Real.log S := by
        have h := (div_le_iff₀ hlogS_pos).mp hll_le; linarith
      linarith
    have hterm2 : (p : ℝ) ^ 2 * Real.log (p : ℝ) ≤
        (1 + η) ^ 2 * (1 + 3 * η) * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by
      have hp2_le : (p : ℝ) ^ 2 ≤ (1 + η) ^ 2 * x ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg p) hp_hi 2
      calc (p : ℝ) ^ 2 * Real.log (p : ℝ)
          ≤ ((1 + η) ^ 2 * x ^ 2) * ((1 / 3 + η) * Real.log S) :=
            mul_le_mul hp2_le hlogp_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) (by positivity)
        _ = (1 + η) ^ 2 * (1 + 3 * η) * (x ^ 2 * ((1 / 3 : ℝ) * Real.log S)) := by ring
        _ = (1 + η) ^ 2 * (1 + 3 * η) * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by rw [hx2_logS]; ring
    -- Remainder terms: ln 2 + 2 * p^2 + 2 * p * (ln 2 / k + ln k) ≤ 20 * η * T3 N
    have hrem : Real.log 2 + 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) * (Real.log 2 / (k : ℝ) + Real.log (k : ℝ)) ≤
        20 * η * T3 N := by
      have hp2_le : (p : ℝ) ^ 2 ≤ 4 * x ^ 2 := by
        have : (p : ℝ) ≤ 2 * x := by nlinarith only [hp_hi, hη_le, hx_pos]
        have := pow_le_pow_left₀ (Nat.cast_nonneg p) this 2; rw [mul_pow] at this; linarith only [this]
      have hx2_le_T3 : x ^ 2 * Real.log S = 3 * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by linarith [hx2_logS]
      have hx2_le : x ^ 2 ≤ 3 * T3 N / Real.log S := by
        rw [le_div_iff₀ hlogS_pos]
        have h3m : 3 * (3 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 3 := by
          rw [h3m13_eq]
          calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        nlinarith only [hx2_le_T3, h3m, hT3_pos]
      have h20_le : (20 : ℝ) ≤ η * Real.log S := by
        have h := (div_le_iff₀ hlogS_pos).mp hll_le
        have hll_nn : 0 ≤ Real.log (Real.log S) := Real.log_nonneg (by
          have : (20 : ℝ) ≤ Real.log S := by
            calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
              _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
          linarith only [this])
        linarith only [h, hll_nn]
      have hinv_logS : 1 / Real.log S ≤ η / 20 := by
        rw [div_le_div_iff₀ hlogS_pos (by norm_num)]; linarith only [h20_le]
      have hp2_small : (p : ℝ) ^ 2 ≤ η * T3 N := by
        calc (p : ℝ) ^ 2 ≤ 4 * x ^ 2 := hp2_le
          _ ≤ 4 * (3 * T3 N / Real.log S) := mul_le_mul_of_nonneg_left hx2_le (by norm_num)
          _ = 12 * (1 / Real.log S) * T3 N := by ring
          _ ≤ 12 * (η / 20) * T3 N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_logS (by norm_num)) hT3_pos.le
          _ ≤ η * T3 N := by nlinarith only [hη_pos, hT3_pos]
      have hlogk_le : Real.log (k : ℝ) ≤ 2 * Real.log (p : ℝ) := by
        have : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (Nat.sub_le (p ^ 2) 1)
        have := Real.log_le_log (Nat.cast_pos.mpr hk1) this
        rwa [Real.log_pow] at this
      have h2plogk : 2 * (p : ℝ) * Real.log (k : ℝ) ≤ 4 * (p : ℝ) ^ 2 := by
        have : Real.log (p : ℝ) ≤ (p : ℝ) := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))).trans (by linarith)
        nlinarith only [this, hlogk_le, Nat.cast_nonneg (α := ℝ) p]
      have hln2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h2p_div_k : 2 * (p : ℝ) * (Real.log 2 / (k : ℝ)) ≤ 1 := by
        have h1 : 2 * (p : ℝ) ≤ (k : ℝ) := by
          have : 2 * p ≤ p ^ 2 - 1 := by
            have : 50 * p ≤ p * p := Nat.mul_le_mul_right p hp_ge50; rw [sq]; omega
          exact_mod_cast this
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        calc 2 * (p : ℝ) * (Real.log 2 / (k : ℝ)) ≤ 2 * (p : ℝ) * (1 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hln2 hk_pos.le) (by positivity)
          _ = 2 * (p : ℝ) / (k : ℝ) := by ring
          _ ≤ 1 := (div_le_one hk_pos).mpr h1
      have h1_le_p2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : 1 ≤ p ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
        exact_mod_cast this
      linarith only [hp2_small, h2plogk, hln2, h2p_div_k, h1_le_p2, hη_pos, hT3_pos]
    -- Assemble all 3 terms!
    have hlogr_mul : 2 * (p : ℝ) * Real.log (r : ℝ) ≤
        2 * (p : ℝ) * (S / (k : ℝ)) + 2 * (p : ℝ) * (Real.log 2 / (k : ℝ) + Real.log (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlogr_hi (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ))
      have hsplit : (S + Real.log 2) / (k : ℝ) = S / (k : ℝ) + Real.log 2 / (k : ℝ) := by ring
      rw [hsplit] at h1; linarith only [h1]
    have hcoeff_tot : (2 / (1 - 3 * η) + (1 + η) ^ 2 * (1 + 3 * η)) * (3 : ℝ) ^ (-(1 : ℝ) / 3) + 20 * η ≤
        (3 : ℝ) ^ ((2 : ℝ) / 3) + ε := by
      have h1 : 2 / (1 - 3 * η) ≤ 2 + 10 * η := by
        rw [div_le_iff₀ (by linarith only [hη_le])]; nlinarith only [hη_pos, hη_le]
      have h2 : (1 + η) ^ 2 * (1 + 3 * η) ≤ 1 + 10 * η := by
        have hη2 : η ^ 2 ≤ η := by nlinarith only [hη_pos, hη_le]
        have hη3 : η ^ 3 ≤ η := by nlinarith only [hη2, hη_pos, hη_le]
        have hexp : (1 + η) ^ 2 * (1 + 3 * η) = 1 + 5 * η + 7 * η ^ 2 + 3 * η ^ 3 := by ring
        nlinarith only [hexp, hη2, hη3, hη_pos, hη_le]
      have h3m13_le1 : (3 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 := by
        rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
      have hη_ε : 40 * η ≤ ε := by
        have : η ≤ ε / 100 := min_le_left _ _; linarith
      calc (2 / (1 - 3 * η) + (1 + η) ^ 2 * (1 + 3 * η)) * (3 : ℝ) ^ (-(1 : ℝ) / 3) + 20 * η
          ≤ (3 + 20 * η) * (3 : ℝ) ^ (-(1 : ℝ) / 3) + 20 * η := by
            have := add_le_add h1 h2
            have hnn : 0 ≤ (3 : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
            nlinarith
        _ = 3 * (3 : ℝ) ^ (-(1 : ℝ) / 3) + 20 * η * (3 : ℝ) ^ (-(1 : ℝ) / 3) + 20 * η := by ring
        _ ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) + 20 * η * 1 + 20 * η := by rw [h3m13_eq]; nlinarith
        _ ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) + ε := by linarith
    have htot : Real.log 2 + 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.log (r : ℝ) + (p : ℝ) ^ 2 * Real.log (p : ℝ) ≤
        ((2 / (1 - 3 * η) + (1 + η) ^ 2 * (1 + 3 * η)) * (3 : ℝ) ^ (-(1 : ℝ) / 3) + 20 * η) * T3 N := by
      linarith [hlogr_mul, hterm1, hterm2, hrem]
    exact htot.trans (mul_le_mul_of_nonneg_right hcoeff_tot hT3_pos.le)

/-! ## Theorem 3(b): Fixed Prime Field `F_ℓ` Separation -/

/-- The prime-power Lucas certificate on the full Johnson layer over the fixed prime field. -/
theorem prime_power_modInt_minrank_le (hHA : HaemersAlonBounds)
    (ℓ a m r : ℕ) [Fact (Nat.Prime ℓ)] (ha : 1 ≤ a)
    (hr : 2 * ((m + 1) * ℓ ^ a - 1) ≤ r) :
    let q := ℓ ^ a
    let k := (m + 1) * q - 1
    minrank (ZMod ℓ) (modIntGraph r k q) ≤ Nat.choose r (q - 1) := by
  intro q k
  have hℓ : 2 ≤ ℓ := (Fact.out : Nat.Prime ℓ).two_le
  have hq : 2 ≤ q :=
    hℓ.trans (by dsimp only [q]; simpa using Nat.pow_le_pow_right (by omega : 0 < ℓ) ha)
  have hqk : q - 1 ≤ k := by
    dsimp only [k]
    have hmul : q ≤ (m + 1) * q := by nlinarith
    omega
  have hkMod : k % q = q - 1 := by
    have heq : k = m * q + (q - 1) := by
      dsimp only [k]
      rw [Nat.add_mul, one_mul]
      omega
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  apply hHA.binomial_fitting_minrank_le r k q (q - 1) (ZMod ℓ) hqk hr
  · intro t htk _ hndvd
    have hne : t % q ≠ q - 1 := by
      intro heq
      exact hndvd ((Nat.modEq_iff_dvd' htk).mp (by
        change t % q = k % q
        rw [heq, hkMod]))
    change ((Nat.choose t (ℓ ^ a - 1) : ℕ) : ZMod ℓ) = 0
    rw [lucas_prime_power_congruence ℓ a t ha, if_neg hne]
  · change ((Nat.choose k (ℓ ^ a - 1) : ℕ) : ZMod ℓ) ≠ 0
    rw [lucas_prime_power_congruence ℓ a k ha, if_pos hkMod]
    exact one_ne_zero

set_option maxHeartbeats 6400000 in
/-- **Theorem 3(b) (`thm:explicit-gaps` part b)**: Fix any prime `ℓ`. For every `ε > 0`,
for all sufficiently large `N`, there exist `a ≥ 1`, `m ≥ 1`, `r ≥ 2 * ((m + 1) * ℓ^a - 1)`,
and an `N`-vertex induced subgraph `H = G(r, (m + 1) * ℓ^a - 1, ℓ^a)[W]` satisfying
`ϑ(Hᶜ) * minrank_{F_ℓ}(H) ≤ exp((c_ℓ^* + ε) * T_3(N))`. -/
theorem explicit_gap_fixed_field
    (hJSDP : JohnsonSchemeSDP) (hHA : HaemersAlonBounds)
    (ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (a m r : ℕ) (W : Finset (JohnsonVertex r ((m + 1) * ℓ ^ a - 1))),
        1 ≤ a ∧ 1 ≤ m ∧ 2 * ((m + 1) * ℓ ^ a - 1) ≤ r ∧ W.card = N ∧
        let H := inducedSubgraph (modIntGraph r ((m + 1) * ℓ ^ a - 1) (ℓ ^ a)) W
        lovaszTheta Hᶜ * (minrank (ZMod ℓ) H : ℝ) ≤
          Real.exp ((cEllStar ℓ + ε) * T3 N) := by
  intro ε hε
  have hℓ2 : 2 ≤ ℓ := (Fact.out : Nat.Prime ℓ).two_le
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < rhoEll ℓ := by unfold rhoEll; positivity
  set η : ℝ := min (ε / (200 * (ℓ : ℝ))) (1 / 100)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 100 := min_le_right _ _
  -- Choose S₀ large enough that q* = (3 S / ln S)^(1/3) ≥ max (100 * ℓ / rhoEll ℓ) 100
  have hlim_q : Filter.Tendsto (fun S : ℝ => (3 * S / Real.log S) ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun S : ℝ => S / Real.log S) Filter.atTop Filter.atTop := by
      have h0 : Filter.Tendsto (fun S : ℝ => Real.log S / S) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      rw [Filter.tendsto_atTop]; intro M
      have hpos : 0 < 1 / max M 1 := by positivity
      filter_upwards [h0.eventually (gt_mem_nhds hpos), Filter.eventually_gt_atTop (1 : ℝ)] with S hS hS1
      have hlog_pos : 0 < Real.log S := Real.log_pos hS1
      rw [div_lt_div_iff₀ (by linarith) (by positivity), one_mul] at hS
      exact (le_max_left M 1).trans ((le_div_iff₀ hlog_pos).mpr (by linarith))
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (by simpa [← mul_div_assoc] using Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) h1)
  have hlim_ll : Filter.Tendsto (fun S : ℝ => (Real.log (Real.log S) + 20 * (ℓ : ℝ)) / Real.log S) Filter.atTop (nhds 0) := by
    have hll : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h20 : Filter.Tendsto (fun x : ℝ => (20 * (ℓ : ℝ)) / x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hsum : Filter.Tendsto (fun x : ℝ => (Real.log x + 20 * (ℓ : ℝ)) / x) Filter.atTop (nhds (0 + 0)) := by
      simpa [add_div] using hll.add h20
    rw [add_zero] at hsum
    exact hsum.comp Real.tendsto_log_atTop
  have hlim_ratio : Filter.Tendsto (fun S : ℝ => Real.log S / (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun S : ℝ => (Real.log S / S) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
      have hcont : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) :=
        continuous_id.rpow_const fun _ => Or.inr (by norm_num)
      have h := hcont.continuousAt.tendsto.comp
        (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
          Filter.Tendsto (fun S : ℝ => Real.log S / S) Filter.atTop (nhds 0))
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] using h
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with S hS
    have hlog_pos : 0 < Real.log S := Real.log_pos hS
    have hS_pos : 0 < S := by linarith
    rw [Real.div_rpow hlog_pos.le hS_pos.le]
    have hl : Real.log S = (Real.log S) ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    conv_rhs => arg 1; rw [hl]
    field_simp [(Real.rpow_pos_of_pos hlog_pos _).ne', (Real.rpow_pos_of_pos hS_pos _).ne']
  have hev : ∀ᶠ S : ℝ in Filter.atTop,
      Real.exp 20 ≤ S ∧
      max (100 * (ℓ : ℝ) / rhoEll ℓ) (100 * (ℓ : ℝ) / η) ≤ (3 * S / Real.log S) ^ ((1 : ℝ) / 3) ∧
      (Real.log (Real.log S) + 20 * (ℓ : ℝ)) / Real.log S ≤ η ∧
      1000 * (ℓ : ℝ) * Real.log S ≤ S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
    have h1 := Filter.eventually_ge_atTop (Real.exp 20)
    have h2 := hlim_q.eventually_ge_atTop (max (100 * (ℓ : ℝ) / rhoEll ℓ) (100 * (ℓ : ℝ) / η))
    have h3 : ∀ᶠ S : ℝ in Filter.atTop, (Real.log (Real.log S) + 20 * (ℓ : ℝ)) / Real.log S ≤ η := by
      filter_upwards [hlim_ll.eventually (gt_mem_nhds hη_pos)] with S hS using hS.le
    have h4 : ∀ᶠ S : ℝ in Filter.atTop,
        1000 * (ℓ : ℝ) * Real.log S ≤ S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
      filter_upwards [hlim_ratio.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (1000 * (ℓ : ℝ)) by positivity)),
        Filter.eventually_gt_atTop (1 : ℝ)] with S hS hS1
      have hpos : 0 < S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) :=
        mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (Real.log_pos hS1) _)
      rw [div_lt_iff₀ hpos] at hS
      have hmul := mul_le_mul_of_nonneg_left hS.le (by positivity : (0 : ℝ) ≤ 1000 * (ℓ : ℝ))
      have hcancel : 1000 * (ℓ : ℝ) * (1 / (1000 * (ℓ : ℝ)) * (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3))) =
          S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by field_simp [hℓpos.ne']
      linarith
    filter_upwards [h1, h2, h3, h4] with S h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  refine ⟨Nat.ceil (Real.exp (max S₀ 100)) + 1, fun N hN => ?_⟩
  set S := Real.log (N : ℝ)
  have hS_ge : max S₀ 100 ≤ S := by
    have h1 : Real.exp (max S₀ 100) ≤ (N : ℝ) := by
      have h2 : (Nat.ceil (Real.exp (max S₀ 100)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ N)
      exact (Nat.le_ceil _).trans h2
    calc max S₀ 100 = Real.log (Real.exp (max S₀ 100)) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  obtain ⟨hS_exp20, hqstar_ge, hll_le, hr_big⟩ := hS₀ S ((le_max_left _ _).trans hS_ge)
  have hS_pos : 0 < S := by linarith [(le_max_right S₀ 100).trans hS_ge]
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith [(le_max_right S₀ 100).trans hS_ge])
  have hT3_pos : 0 < T3 N := mul_pos (Real.rpow_pos_of_pos hS_pos _) (Real.rpow_pos_of_pos hlogS_pos _)
  set qstar := (3 * S / Real.log S) ^ ((1 : ℝ) / 3)
  have hqstar_pos : 0 < qstar := by positivity
  -- Pick a ≥ 1 such that q = ℓ^a satisfies ρ := q / qstar ∈ [rhoEll ℓ, ℓ * rhoEll ℓ)
  -- Specifically, a = Nat.clog ℓ (Nat.ceil (rhoEll ℓ * qstar))
  have htarget_ge : (ℓ : ℝ) ≤ rhoEll ℓ * qstar := by
    have h1 : 100 * (ℓ : ℝ) / rhoEll ℓ ≤ qstar := (le_max_left _ _).trans hqstar_ge
    have := (div_le_iff₀ hρ_pos).mp h1
    linarith
  set T_nat := Nat.ceil (rhoEll ℓ * qstar)
  set a := Nat.clog ℓ T_nat
  have ha1 : 1 ≤ a := by
    have hT_ge2 : 2 ≤ T_nat := by
      have : (2 : ℝ) ≤ rhoEll ℓ * qstar := by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ2]
      exact_mod_cast (this.trans (Nat.le_ceil _))
    exact Nat.clog_pos (by omega) (by omega)
  set q := ℓ ^ a
  have hq_ge_target : rhoEll ℓ * qstar ≤ (q : ℝ) := by
    have h1 : T_nat ≤ ℓ ^ a := Nat.le_pow_clog (by omega) T_nat
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hq_lt_mul : (q : ℝ) ≤ (ℓ : ℝ) * rhoEll ℓ * qstar + (ℓ : ℝ) := by
    have h1 : ℓ ^ (a - 1) < T_nat := by
      have hT_gt1 : 1 < T_nat := by
        have : (2 : ℝ) ≤ rhoEll ℓ * qstar := by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ2]
        have : (2 : ℝ) ≤ (T_nat : ℝ) := this.trans (Nat.le_ceil _)
        exact_mod_cast (by linarith : (1 : ℝ) < (T_nat : ℝ))
      exact Nat.pow_pred_clog_lt_self ℓ hT_gt1
    have h2 : q = ℓ * ℓ ^ (a - 1) := by dsimp only [q]; rw [← pow_succ', Nat.sub_add_cancel ha1]
    have h3 : (q : ℝ) ≤ (ℓ : ℝ) * (T_nat : ℝ) := by
      have : q ≤ ℓ * T_nat := by rw [h2]; exact Nat.mul_le_mul_left ℓ h1.le
      exact_mod_cast this
    have h4 : (T_nat : ℝ) < rhoEll ℓ * qstar + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  set ρ := (q : ℝ) / qstar
  have hρ_lo : rhoEll ℓ ≤ ρ := (le_div_iff₀ hqstar_pos).mpr hq_ge_target
  have hℓρ_ge1 : 1 ≤ (ℓ : ℝ) * rhoEll ℓ := by
    unfold rhoEll
    have h1' : (1 : ℝ) ≤ (ℓ : ℝ) ^ ((3 : ℝ) / 2) * ((Real.sqrt (ℓ : ℝ) + 1) / (2 * (ℓ : ℝ))) := by
      have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      have hsℓ : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hpow : (ℓ : ℝ) ^ ((3 : ℝ) / 2) = (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hℓpos.le (by norm_num)]; norm_num
      rw [hpow]
      have : (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) * ((Real.sqrt (ℓ : ℝ) + 1) / (2 * (ℓ : ℝ))) =
          Real.sqrt (ℓ : ℝ) * (Real.sqrt (ℓ : ℝ) + 1) / 2 := by field_simp [hℓpos.ne']
      rw [this]
      have hsq : Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) := Real.mul_self_sqrt hℓpos.le
      nlinarith
    have h2' := Real.rpow_le_rpow (by norm_num) h1' (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hℓpos.le] at h2'
    norm_num at h2'
    exact h2'
  have hρ_hi : ρ ≤ (ℓ : ℝ) * rhoEll ℓ * (1 + η) := by
    rw [div_le_iff₀ hqstar_pos]
    have h1 : 100 * (ℓ : ℝ) / η ≤ qstar := (le_max_right _ _).trans hqstar_ge
    have h2 : (ℓ : ℝ) ≤ η * qstar := by
      have := (div_le_iff₀ hη_pos).mp h1; linarith
    nlinarith
  -- Set m = Nat.floor (ρ^(-1/2) * qstar) and k = (m + 1) * q - 1
  set m := Nat.floor (qstar / Real.sqrt ρ)
  have hm_ge50 : 50 ≤ m := by
    have hρ_lt : Real.sqrt ρ ≤ 2 * (ℓ : ℝ) := by
      have hρ_le_2ℓ : ρ ≤ 2 * (ℓ : ℝ) := by
        have hρ_le1 : rhoEll ℓ ≤ 1 := by
          unfold rhoEll
          refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
          rw [div_le_one (by positivity)]
          have hsℓ : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) := by
            have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
            have := Real.mul_self_sqrt hℓpos.le; nlinarith [Real.sqrt_nonneg (ℓ : ℝ)]
          have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
          linarith
        nlinarith
      have : Real.sqrt ρ ≤ Real.sqrt (4 * (ℓ : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ2])
      rw [show 4 * (ℓ : ℝ) ^ 2 = (2 * (ℓ : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
      exact this
    have h1 : (50 : ℝ) ≤ qstar / Real.sqrt ρ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le hρ_pos hρ_lo))]
      have hq100 : 100 * (ℓ : ℝ) ≤ qstar := by
        have h := (le_max_right _ _).trans hqstar_ge
        have : 100 * (ℓ : ℝ) ≤ 100 * (ℓ : ℝ) / η := by
          rw [le_div_iff₀ hη_pos]; nlinarith
        exact this.trans h
      nlinarith
    exact Nat.le_floor h1
  set k := (m + 1) * q - 1
  have hq2 : 2 ≤ q := by
    have : ℓ ^ 1 ≤ ℓ ^ a := Nat.pow_le_pow_right (by omega) ha1
    rw [pow_one] at this; omega
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ k := by
    dsimp only [k]; have : 2 * 2 ≤ (m + 1) * q := Nat.mul_le_mul (by omega) hq2; omega
  -- Choose minimal r ≥ 2 * k with choose r k ≥ N
  have hex_r : ∃ r : ℕ, 2 * k ≤ r ∧ N ≤ Nat.choose r k := by
    refine ⟨max (2 * k) (N + k), le_max_left _ _, ?_⟩
    have hle : N ≤ max (2 * k) (N + k) := le_trans (Nat.le_add_right N k) (le_max_right _ _)
    have h1 : max (2 * k) (N + k) ≤ Nat.choose (max (2 * k) (N + k)) 1 := by simp
    have hmono : Nat.choose (max (2 * k) (N + k)) 1 ≤ Nat.choose (max (2 * k) (N + k)) k :=
      choose_one_le_choose (max (2 * k) (N + k)) k hk1 (le_max_left _ _)
    omega
  set r := Nat.find hex_r
  have hr_spec := Nat.find_spec hex_r
  have hr_2k : 2 * k ≤ r := hr_spec.1
  have hN_le_ch : N ≤ Nat.choose r k := hr_spec.2
  -- Key parameter relations: k ≈ √ρ * qstar^2, ln r ≈ S / k = ρ^(-1/2) * 3^(-2/3) * S^(1/3) * (ln S)^(2/3)
  have hρ_le_2ℓ : ρ ≤ 2 * (ℓ : ℝ) := by
    have hρ_le1 : rhoEll ℓ ≤ 1 := by
      unfold rhoEll
      refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
      rw [div_le_one (by positivity)]
      have hsℓ : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) := by
        have := Real.mul_self_sqrt hℓpos.le; nlinarith [Real.sqrt_nonneg (ℓ : ℝ), show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ2]
      linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ2]
    nlinarith
  have hm_hi : (m : ℝ) ≤ qstar / Real.sqrt ρ := Nat.floor_le (by positivity)
  have hm_lo : (1 - η) * (qstar / Real.sqrt ρ) ≤ (m : ℝ) := by
    have h1 : qstar / Real.sqrt ρ - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 1 ≤ η * (qstar / Real.sqrt ρ) := by
      rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le hρ_pos hρ_lo))]
      have hq_eta : 100 * (ℓ : ℝ) / η ≤ qstar := (le_max_right _ _).trans hqstar_ge
      have h1' : 100 * (ℓ : ℝ) ≤ η * qstar := by
        have := (div_le_iff₀ hη_pos).mp hq_eta; linarith only [this]
      have hsρ : Real.sqrt ρ ≤ 2 * (ℓ : ℝ) := by
        have : Real.sqrt ρ ≤ Real.sqrt ((2 * (ℓ : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ2])
        rwa [Real.sqrt_sq (by positivity)] at this
      linarith
    linarith
  have hk_hi : (k : ℝ) ≤ 2 * Real.sqrt ρ * qstar ^ 2 := by
    have h1 : (k : ℝ) ≤ ((m : ℝ) + 1) * (q : ℝ) := by exact_mod_cast (Nat.sub_le ((m + 1) * q) 1)
    have hq_eq : (q : ℝ) = ρ * qstar := (div_mul_cancel₀ _ hqstar_pos.ne').symm
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (qstar / Real.sqrt ρ) := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt (lt_of_lt_of_le hρ_pos hρ_lo).le
    calc (k : ℝ) ≤ ((m : ℝ) + 1) * (q : ℝ) := h1
      _ ≤ (2 * (qstar / Real.sqrt ρ)) * (ρ * qstar) := by
          rw [hq_eq]; exact mul_le_mul_of_nonneg_right hm1_le (by positivity)
      _ = 2 * Real.sqrt ρ * qstar ^ 2 := by
          field_simp [(Real.sqrt_pos.mpr (lt_of_lt_of_le hρ_pos hρ_lo)).ne']
          nlinarith [hsq]
  have hk_lo : (1 - 2 * η) * Real.sqrt ρ * qstar ^ 2 ≤ (k : ℝ) := by
    have hq_eq : (q : ℝ) = ρ * qstar := (div_mul_cancel₀ _ hqstar_pos.ne').symm
    have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt (lt_of_lt_of_le hρ_pos hρ_lo).le
    have hmq : (m : ℝ) * (q : ℝ) ≤ (k : ℝ) := by
      have : m * q ≤ (m + 1) * q - 1 := by rw [Nat.add_mul, one_mul]; omega
      exact_mod_cast this
    calc (1 - 2 * η) * Real.sqrt ρ * qstar ^ 2
        ≤ (1 - η) * Real.sqrt ρ * qstar ^ 2 := by nlinarith [Real.sqrt_nonneg ρ, sq_nonneg qstar]
      _ = ((1 - η) * (qstar / Real.sqrt ρ)) * (ρ * qstar) := by
          field_simp [(Real.sqrt_pos.mpr (lt_of_lt_of_le hρ_pos hρ_lo)).ne']
          nlinarith [hsq]
      _ ≤ (m : ℝ) * (q : ℝ) := by rw [← hq_eq]; exact mul_le_mul_of_nonneg_right hm_lo (by positivity)
      _ ≤ (k : ℝ) := hmq
  -- Now r > 2k, choose r k ≤ 2N, and r ≥ 64 k^9 (exact same algebra as Part (a))
  have hk_le_S_bound : (k : ℝ) ≤ 12 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by
    have hq2 : qstar ^ 2 = (3 * S / Real.log S) ^ ((2 : ℝ) / 3) := by
      dsimp only [qstar]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h3S : (3 * S / Real.log S) ^ ((2 : ℝ) / 3) ≤ 3 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by
      rw [Real.div_rpow (by positivity) hlogS_pos.le, Real.mul_rpow (by norm_num) hS_pos.le]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
      calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have hsρ : Real.sqrt ρ ≤ 2 * (ℓ : ℝ) := by
      have : Real.sqrt ρ ≤ Real.sqrt ((2 * (ℓ : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ2])
      rwa [Real.sqrt_sq (by positivity)] at this
    calc (k : ℝ) ≤ 2 * Real.sqrt ρ * qstar ^ 2 := hk_hi
      _ ≤ 2 * (2 * (ℓ : ℝ)) * (3 * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3)) := by
          rw [hq2]; exact mul_le_mul (by linarith) h3S (by positivity) (by positivity)
      _ = 12 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by ring
  have hch_le_2N : (Nat.choose r k : ℝ) ≤ 2 * (N : ℝ) := by
    by_cases hr_eq : r = 2 * k
    · exfalso
      have h4k : (Nat.choose (2 * k) k : ℝ) ≤ (4 : ℝ) ^ k := by
        have h1 : Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow (2 * k) k
        have h2 : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
        exact_mod_cast (h2 ▸ h1)
      have hlog4k : (k : ℝ) * Real.log 4 < S := by
        have hlog4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
        have hS_split : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
        have h24 : 24 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) < S := by
          rw [div_lt_iff₀ (Real.rpow_pos_of_pos hlogS_pos _)]
          have h20 : (20 : ℝ) ≤ Real.log S := by
            calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
              _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
          have hbig : 24 * (ℓ : ℝ) < S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by nlinarith only [h20, hr_big, hℓpos]
          have hS23_pos : 0 < S ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hS_pos ((2 : ℝ) / 3)
          calc 24 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3)
              < (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3)) * S ^ ((2 : ℝ) / 3) :=
                mul_lt_mul_of_pos_right hbig hS23_pos
            _ = (S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3)) * (Real.log S) ^ ((2 : ℝ) / 3) := by ring
            _ = S * (Real.log S) ^ ((2 : ℝ) / 3) := by rw [← hS_split]
        have h4 : (k : ℝ) * Real.log 4 ≤ 24 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) := by
          have hmul := mul_le_mul hk_le_S_bound hlog4 (Real.log_nonneg (by norm_num)) (by positivity)
          linarith only [hmul, show 12 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) * 2 =
            24 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3) / (Real.log S) ^ ((2 : ℝ) / 3) by ring]
        linarith only [h4, h24]
      have hlt : (Nat.choose (2 * k) k : ℝ) < (N : ℝ) := by
        have h1 : (4 : ℝ) ^ k < Real.exp S := by
          rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 4) k), Real.log_pow]
          exact Real.exp_lt_exp.mpr hlog4k
        rw [Real.exp_log (by exact_mod_cast (by omega : 0 < N))] at h1
        exact h4k.trans_lt h1
      rw [hr_eq] at hN_le_ch
      have : (N : ℝ) ≤ (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hN_le_ch
      linarith
    · have hr_gt : 2 * k < r := lt_of_le_of_ne hr_2k (Ne.symm hr_eq)
      have hmin := Nat.find_min hex_r (show r - 1 < r by omega)
      push_neg at hmin
      have hprev : Nat.choose (r - 1) k < N := hmin (by omega)
      have hstep : Nat.choose r k * (r - k) = r * Nat.choose (r - 1) k := by
        have h1 : Nat.choose r k = Nat.choose r (r - k) := (Nat.choose_symm (by omega)).symm
        have h2 : Nat.choose (r - 1) k = Nat.choose (r - 1) (r - 1 - k) := (Nat.choose_symm (by omega)).symm
        rw [h1, h2]
        have hr_eq' : (r - 1) + 1 = r := by omega
        have hrk_eq : (r - 1 - k) + 1 = r - k := by omega
        have hadd := Nat.add_one_mul_choose_eq (r - 1) (r - 1 - k)
        rw [hr_eq', hrk_eq] at hadd; linarith only [hadd]
      have h2le : Nat.choose r k ≤ 2 * Nat.choose (r - 1) k := by
        have hrle : r ≤ 2 * (r - k) := by omega
        have hmul : Nat.choose r k * (r - k) ≤ (2 * Nat.choose (r - 1) k) * (r - k) := by
          rw [hstep]
          calc r * Nat.choose (r - 1) k ≤ (2 * (r - k)) * Nat.choose (r - 1) k := Nat.mul_le_mul_right _ hrle
            _ = (2 * Nat.choose (r - 1) k) * (r - k) := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      exact_mod_cast (by omega : Nat.choose r k ≤ 2 * N)
  have hlogr_hi : Real.log (r : ℝ) ≤ (S + Real.log 2) / (k : ℝ) + Real.log (k : ℝ) := by
    have h1 := pow_div_le_choose r k hk1 (by omega)
    have h2 : ((r : ℝ) / (k : ℝ)) ^ k ≤ 2 * (N : ℝ) := h1.trans hch_le_2N
    have h3 := Real.log_le_log (pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hk1)) k) h2
    rw [Real.log_pow, Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr hk1).ne',
      Real.log_mul (by norm_num) (Nat.cast_pos.mpr (by omega : 0 < N)).ne'] at h3
    rw [← sub_le_iff_le_add, le_div_iff₀ (Nat.cast_pos.mpr hk1)]; linarith
  have hlogr_lo : S / (k : ℝ) - 1 ≤ Real.log (r : ℝ) := by
    have h1 := choose_le_exp_mul_div_pow r k hk1 (by omega)
    have hN_le_chR : (N : ℝ) ≤ (Nat.choose r k : ℝ) := by exact_mod_cast hN_le_ch
    have h2 : (N : ℝ) ≤ (Real.exp 1 * (r : ℝ) / (k : ℝ)) ^ k := hN_le_chR.trans h1
    have h3 := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < N)) h2
    rw [Real.log_pow, Real.log_div (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))).ne' (Nat.cast_pos.mpr hk1).ne',
      Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr (by omega)).ne', Real.log_exp] at h3
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
    nlinarith only [h3, hk_pos, Real.log_nonneg (by exact_mod_cast hk1 : (1 : ℝ) ≤ k)]
  have hr_64k9 : 64 * k ^ 9 ≤ r := by
    have hlog_lhs : Real.log (64 * (k : ℝ) ^ 9) ≤ Real.log (r : ℝ) := by
      have h20 : (20 : ℝ) ≤ Real.log S := by
        calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
          _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
      have hS_split : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
      have hk_le_S : (k : ℝ) ≤ S := by
        refine hk_le_S_bound.trans ?_
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hlogS_pos _)]
        have hbig : 12 * (ℓ : ℝ) ≤ S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by nlinarith only [h20, hr_big, hℓpos]
        have hS23_pos : 0 < S ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hS_pos ((2 : ℝ) / 3)
        calc 12 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3)
            ≤ (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3)) * S ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hbig hS23_pos.le
          _ = (S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3)) * (Real.log S) ^ ((2 : ℝ) / 3) := by ring
          _ = S * (Real.log S) ^ ((2 : ℝ) / 3) := by rw [← hS_split]
      have hlog64 : Real.log (64 * (k : ℝ) ^ 9) ≤ 10 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have h64 : Real.log 64 ≤ Real.log S := Real.log_le_log (by norm_num) (by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h64e : (64 : ℝ) ≤ Real.exp 20 := by
            calc (64 : ℝ) = 2 ^ 6 := by norm_num
              _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2e 6
              _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ Real.exp 20 := Real.exp_le_exp.mpr (by norm_num)
          linarith only [h64e, hS_exp20])
        have hlk := Real.log_le_log (Nat.cast_pos.mpr hk1) hk_le_S
        push_cast; linarith only [h64, hlk]
      have hSk_ge : 10 * Real.log S + 1 ≤ S / (k : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hk1)]
        refine (mul_le_mul_of_nonneg_left hk_le_S_bound (by positivity)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hlogS_pos _)]
        have hle_rhs : (10 * Real.log S + 1) * (12 * (ℓ : ℝ)) ≤ S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
          nlinarith only [h20, hr_big, hℓpos]
        calc (10 * Real.log S + 1) * (12 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3))
            = ((10 * Real.log S + 1) * (12 * (ℓ : ℝ))) * S ^ ((2 : ℝ) / 3) := by ring
          _ ≤ (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3)) * S ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hle_rhs (by positivity)
          _ = (S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3)) * (Real.log S) ^ ((2 : ℝ) / 3) := by ring
          _ = S * (Real.log S) ^ ((2 : ℝ) / 3) := by rw [← hS_split]
      linarith
    have hR : 64 * (k : ℝ) ^ 9 ≤ (r : ℝ) := by
      calc 64 * (k : ℝ) ^ 9 = Real.exp (Real.log (64 * (k : ℝ) ^ 9)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log (r : ℝ)) := Real.exp_le_exp.mpr hlog_lhs
        _ = (r : ℝ) := Real.exp_log (Nat.cast_pos.mpr (by omega))
    exact_mod_cast hR
  -- Pick any N-element subset W of JohnsonVertex r k
  have hN_le_univ : N ≤ (Finset.univ : Finset (JohnsonVertex r k)).card := by
    rw [Finset.card_univ, card_johnsonVertex]; exact hN_le_ch
  obtain ⟨W, -, hW_card⟩ := Finset.exists_subset_card_eq hN_le_univ
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨a, m, r, W, ha1, hm1, hr_2k, hW_card, ?_⟩
  -- 1. minrank_{F_ℓ}(H) ≤ choose r (q - 1) via Lucas's prime-power congruence!
  have hq_le_k : q ≤ k := by
    dsimp only [k]; have : 2 * q ≤ (m + 1) * q := Nat.mul_le_mul_right q (by omega); omega
  have hmin_le : (minrank (ZMod ℓ) (inducedSubgraph (modIntGraph r k q) W) : ℝ) ≤ (Nat.choose r (q - 1) : ℝ) := by
    have h1 := hHA.minrank_induced_le (ZMod ℓ) (modIntGraph r k q) W
    have h2 := prime_power_modInt_minrank_le hHA ℓ a m r ha1 hr_2k
    exact_mod_cast h1.trans h2
  -- 2. ϑ(Hᶜ) ≤ 2 * ckp m q * r^m via Theorem 2!
  have hth_le : lovaszTheta (inducedSubgraph (modIntGraph r k q) W)ᶜ ≤ 2 * ckp m q * (r : ℝ) ^ m := by
    have hmono : lovaszTheta (inducedSubgraph (modIntGraph r k q) W)ᶜ ≤ lovaszTheta (modIntGraph r k q)ᶜ := by
      have heq : (inducedSubgraph (modIntGraph r k q) W)ᶜ = inducedSubgraph (modIntGraph r k q)ᶜ W := by
        ext u v; simp only [inducedSubgraph, SimpleGraph.compl_adj, ne_eq, Subtype.ext_iff]
      rw [heq]; exact lovaszTheta_inducedSubgraph_le _ W hW_ne
    have hthm2 := exact_lovasz_theta_modIntGraph hJSDP r q m hq2 hm1 hr_64k9
    rcases hthm2 with ⟨-, y, -, -, -, hhi⟩
    have h32 : 1 + 32 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 2 := by
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have h64 : 64 * (k : ℝ) ^ 9 ≤ (r : ℝ) := by exact_mod_cast hr_64k9
      have : 32 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; linarith
      linarith
    have hckp_nn : 0 ≤ ckp m q := by
      unfold ckp; exact div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    exact hmono.trans (hhi.trans (by
      calc (1 + 32 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m q * (r : ℝ) ^ m
          ≤ 2 * ckp m q * (r : ℝ) ^ m := by
            nlinarith [mul_nonneg hckp_nn (pow_nonneg (Nat.cast_nonneg (α := ℝ) r) m)]))
  -- 3. Combine the three logarithmic terms:
  -- ln minrank ≤ q * ln r ≈ √ρ * 3^(-1/3) * T3
  -- m * ln r ≈ ρ^(-1) * 3^(-1/3) * T3
  -- ln ckp(m, q) ≤ m * q * ln(m + 1) + m * q ≈ √ρ * 3^(-1/3) * T3
  -- Total ≈ (2√ρ + ρ⁻¹) * 3^(-1/3) * T3 ≤ cEllStar ℓ * T3 (by cEllStar_endpoint_balance)!
  have hprod_le : lovaszTheta (inducedSubgraph (modIntGraph r k q) W)ᶜ *
      (minrank (ZMod ℓ) (inducedSubgraph (modIntGraph r k q) W) : ℝ) ≤
      Real.exp (Real.log 2 + ((m : ℝ) + 1) * (q : ℝ) + ((q : ℝ) + (m : ℝ)) * Real.log (r : ℝ) +
        (m : ℝ) * (q : ℝ) * Real.log ((m : ℝ) + 1)) := by
    have hckp_bd := ckp_le_exp_mul_pow m q hm1 hq2
    have hch_bd := choose_le_exp_mul_div_pow r (q - 1) (by omega) (by omega)
    have hch_simp : (Nat.choose r (q - 1) : ℝ) ≤ Real.exp ((q : ℝ) - 1) * (r : ℝ) ^ (q - 1) := by
      refine hch_bd.trans ?_
      have h1 : Real.exp 1 * (r : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ Real.exp 1 * (r : ℝ) :=
        div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ q - 1))
      calc (Real.exp 1 * (r : ℝ) / ((q - 1 : ℕ) : ℝ)) ^ (q - 1)
          ≤ (Real.exp 1 * (r : ℝ)) ^ (q - 1) := pow_le_pow_left₀ (by positivity) h1 _
        _ = (Real.exp 1) ^ (q - 1) * (r : ℝ) ^ (q - 1) := mul_pow _ _ _
        _ = Real.exp ((q : ℝ) - 1) * (r : ℝ) ^ (q - 1) := by
            rw [← Real.exp_nat_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ q)]; simp
    have hcomb := mul_le_mul
      (hth_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hckp_bd (by norm_num)) (by positivity)))
      (hmin_le.trans hch_simp) (Nat.cast_nonneg _) (by positivity)
    refine hcomb.trans ?_
    have h2_eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    have hm_pow : ((m : ℝ) + 1) ^ (m * (q - 1)) = Real.exp (((m * (q - 1) : ℕ) : ℝ) * Real.log ((m : ℝ) + 1)) := by
      rw [← Real.exp_log (pow_pos (by positivity) _), Real.log_pow]
    have hr_pow1 : (r : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (r : ℝ)) := by
      rw [← Real.exp_log (pow_pos (Nat.cast_pos.mpr (by omega)) _), Real.log_pow]
    have hr_pow2 : (r : ℝ) ^ (q - 1) = Real.exp (((q - 1 : ℕ) : ℝ) * Real.log (r : ℝ)) := by
      rw [← Real.exp_log (pow_pos (Nat.cast_pos.mpr (by omega)) _), Real.log_pow]
    conv_lhs => rw [h2_eq, hm_pow, hr_pow1, hr_pow2]
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmq_le : ((m * (q - 1) : ℕ) : ℝ) ≤ (m : ℝ) * (q : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left m (Nat.sub_le q 1))
    have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.sub_le q 1)
    have hlogm_nn : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
    nlinarith
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  -- Bound exponent using f(ρ) = 2√ρ + ρ⁻¹ ≤ f(rhoEll ℓ) * (1 + O(η))
  have hbal := cEllStar_endpoint_balance ℓ hℓ2
  set ρ' : ℝ := min ρ ((ℓ : ℝ) * rhoEll ℓ)
  have hρ'_lo : rhoEll ℓ ≤ ρ' := le_min hρ_lo (by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    nlinarith)
  have hρ'_hi : ρ' ≤ (ℓ : ℝ) * rhoEll ℓ := min_le_right _ _
  have hf_ρ' : 2 * Real.sqrt ρ' + ρ'⁻¹ ≤ (3 : ℝ) ^ ((1 : ℝ) / 3) * cEllStar ℓ := by
    have h1 := hbal.2.2 ρ' hρ'_lo hρ'_hi
    have h2 := hbal.1
    have h3 : (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
    have h4 := congrArg (fun z => (3 : ℝ) ^ ((1 : ℝ) / 3) * z) h2
    rw [← mul_assoc, h3, one_mul] at h4
    linarith
  have hρ_le_ρ' : ρ ≤ (1 + η) * ρ' := by
    dsimp only [ρ']
    by_cases h : ρ ≤ (ℓ : ℝ) * rhoEll ℓ
    · rw [min_eq_left h]; nlinarith [lt_of_lt_of_le hρ_pos hρ_lo]
    · rw [min_eq_right (le_of_not_ge h)]; linarith [hρ_hi]
  have hρ'_le_ρ : ρ' ≤ ρ := min_le_left _ _
  have hf_ρ : 2 * Real.sqrt ρ + ρ⁻¹ ≤ (1 + η) * ((3 : ℝ) ^ ((1 : ℝ) / 3) * cEllStar ℓ) := by
    have h1 : Real.sqrt ρ ≤ (1 + η) * Real.sqrt ρ' := by
      have hsq : Real.sqrt ρ ≤ Real.sqrt ((1 + η) ^ 2 * ρ') :=
        Real.sqrt_le_sqrt (calc ρ ≤ (1 + η) * ρ' := hρ_le_ρ'
          _ ≤ (1 + η) ^ 2 * ρ' := mul_le_mul_of_nonneg_right (by nlinarith only [hη_pos]) (lt_of_lt_of_le hρ_pos hρ'_lo).le)
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hη_pos])] at hsq
    have h2 : ρ⁻¹ ≤ ρ'⁻¹ := inv_anti₀ (lt_of_lt_of_le hρ_pos hρ'_lo) hρ'_le_ρ
    have h3 : ρ'⁻¹ ≤ (1 + η) * ρ'⁻¹ := by
      have : 0 ≤ ρ'⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hρ_pos hρ'_lo).le
      nlinarith only [this, hη_pos]
    nlinarith only [h1, h2, h3, hf_ρ', hη_pos]
  have hSq : S / qstar = (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by
    dsimp only [qstar]; unfold T3
    rw [Real.div_rpow (by positivity) hlogS_pos.le, Real.mul_rpow (by norm_num) hS_pos.le,
      neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← div_eq_inv_mul]
    have hS_sp : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
    conv_lhs => arg 1; rw [hS_sp]
    field_simp [(Real.rpow_pos_of_pos hS_pos _).ne', (Real.rpow_pos_of_pos hlogS_pos _).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne']
    ring
  have hq2_logS : qstar ^ 2 * ((1 / 3 : ℝ) * Real.log S) = (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by
    dsimp only [qstar]; unfold T3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [Real.div_rpow (by positivity) hlogS_pos.le, Real.mul_rpow (by norm_num) hS_pos.le]
    have hl_sp : Real.log S = (Real.log S) ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hlogS_pos]; norm_num
    have h3_sp : (3 : ℝ) ^ ((2 : ℝ) / 3) = 3 * (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (3 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
    conv_lhs => arg 2; arg 2; rw [hl_sp]
    field_simp [(Real.rpow_pos_of_pos hlogS_pos _).ne']
    dsimp only [S]; rw [h3_sp]
  -- Bound ((q + m) * S / k + m * q * ln(m + 1)) ≤ (1 + 10 η) * (2√ρ + ρ⁻¹) * 3^(-1/3) * T3 N!
  have hmain_bound : ((q : ℝ) + (m : ℝ)) * (S / (k : ℝ)) + (m : ℝ) * (q : ℝ) * Real.log ((m : ℝ) + 1) ≤
      ((1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) + (1 + 3 * η) * Real.sqrt ρ) * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by
    have hq_eq : (q : ℝ) = ρ * qstar := (div_mul_cancel₀ _ hqstar_pos.ne').symm
    have hsρ_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr (lt_of_lt_of_le hρ_pos hρ_lo)
    have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt (lt_of_lt_of_le hρ_pos hρ_lo).le
    have hqm_div_k : ((q : ℝ) + (m : ℝ)) / (k : ℝ) ≤ (1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) / qstar := by
      have h1 : (q : ℝ) + (m : ℝ) ≤ (Real.sqrt ρ + ρ⁻¹) * (Real.sqrt ρ * qstar) := by
        have hm_eq : qstar / Real.sqrt ρ = ρ⁻¹ * (Real.sqrt ρ * qstar) := by
          field_simp [hsρ_pos.ne', (lt_of_lt_of_le hρ_pos hρ_lo).ne']; nlinarith [hsq]
        have hq_eq' : (q : ℝ) = Real.sqrt ρ * (Real.sqrt ρ * qstar) := by rw [hq_eq]; nlinarith [hsq]
        linarith [hm_hi]
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hk1) hqstar_pos]
      calc ((q : ℝ) + (m : ℝ)) * qstar
          ≤ ((Real.sqrt ρ + ρ⁻¹) * (Real.sqrt ρ * qstar)) * qstar := mul_le_mul_of_nonneg_right h1 hqstar_pos.le
        _ = (1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) * ((1 - 2 * η) * Real.sqrt ρ * qstar ^ 2) := by
            field_simp [(by linarith only [hη_le] : 1 - 2 * η ≠ 0)]
        _ ≤ (1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hk_lo
              (mul_nonneg (div_nonneg (by norm_num) (by linarith only [hη_le]))
                (add_nonneg hsρ_pos.le (inv_nonneg.mpr (lt_of_lt_of_le hρ_pos hρ_lo).le)))
    have ht1 : ((q : ℝ) + (m : ℝ)) * (S / (k : ℝ)) ≤
        (1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by
      calc ((q : ℝ) + (m : ℝ)) * (S / (k : ℝ)) = (((q : ℝ) + (m : ℝ)) / (k : ℝ)) * S := by ring
        _ ≤ ((1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) / qstar) * S := mul_le_mul_of_nonneg_right hqm_div_k hS_pos.le
        _ = (1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) * (S / qstar) := by ring
        _ = (1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by rw [hSq]; ring
    have hlogm_le : Real.log ((m : ℝ) + 1) ≤ (1 / 3 + η) * Real.log S := by
      have hm1_le : (m : ℝ) + 1 ≤ 2 * (qstar / Real.sqrt ρ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      have hρ_ge : (1 : ℝ) / (2 * (ℓ : ℝ)) ≤ Real.sqrt ρ := by
        have h1 : (1 : ℝ) / (ℓ : ℝ) ≤ ρ := by
          have := hℓρ_ge1; rw [div_le_iff₀ hℓpos]; nlinarith [hρ_lo]
        have h2 : (1 : ℝ) / (4 * (ℓ : ℝ) ^ 2) ≤ ρ := by
          refine le_trans ?_ h1
          rw [div_le_div_iff₀ (by positivity) hℓpos]
          nlinarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ2]
        have h3 := Real.sqrt_le_sqrt h2
        rw [show (1 : ℝ) / (4 * (ℓ : ℝ) ^ 2) = (1 / (2 * (ℓ : ℝ))) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h3
        exact h3
      have hm1_le2 : (m : ℝ) + 1 ≤ 4 * (ℓ : ℝ) * qstar := by
        refine hm1_le.trans ?_
        rw [mul_div_assoc', div_le_iff₀ hsρ_pos]
        calc 2 * qstar = 4 * (ℓ : ℝ) * qstar * (1 / (2 * (ℓ : ℝ))) := by field_simp [hℓpos.ne']; ring
          _ ≤ 4 * (ℓ : ℝ) * qstar * Real.sqrt ρ := mul_le_mul_of_nonneg_left hρ_ge (by positivity)
      have hlog := Real.log_le_log (by positivity) hm1_le2
      rw [Real.log_mul (by positivity) hqstar_pos.ne'] at hlog
      have hlogq : Real.log qstar = (1 / 3 : ℝ) * (Real.log 3 + Real.log S - Real.log (Real.log S)) := by
        dsimp only [qstar]
        rw [Real.log_rpow (by positivity), Real.log_div (by positivity) hlogS_pos.ne',
          Real.log_mul (by norm_num) hS_pos.ne']
      rw [hlogq] at hlog
      have hlog4ℓ : Real.log (4 * (ℓ : ℝ)) + (1 / 3 : ℝ) * Real.log 3 ≤ 20 * (ℓ : ℝ) := by
        have h1 : Real.log (4 * (ℓ : ℝ)) ≤ 4 * (ℓ : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have h2 : Real.log 3 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ2]
      have hll_nn : 0 ≤ Real.log (Real.log S) := Real.log_nonneg (by
        have : (20 : ℝ) ≤ Real.log S := by
          calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
            _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
        linarith)
      have h20_le : 20 * (ℓ : ℝ) ≤ η * Real.log S := by
        have h := (div_le_iff₀ hlogS_pos).mp hll_le; linarith
      linarith
    have hmq_le : (m : ℝ) * (q : ℝ) ≤ Real.sqrt ρ * qstar ^ 2 := by
      rw [hq_eq]
      calc (m : ℝ) * (ρ * qstar) ≤ (qstar / Real.sqrt ρ) * (ρ * qstar) := mul_le_mul_of_nonneg_right hm_hi (by positivity)
        _ = Real.sqrt ρ * qstar ^ 2 := by field_simp [hsρ_pos.ne']; nlinarith [hsq]
    have ht2 : (m : ℝ) * (q : ℝ) * Real.log ((m : ℝ) + 1) ≤
        (1 + 3 * η) * Real.sqrt ρ * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by
      calc (m : ℝ) * (q : ℝ) * Real.log ((m : ℝ) + 1)
          ≤ (Real.sqrt ρ * qstar ^ 2) * ((1 / 3 + η) * Real.log S) :=
            mul_le_mul hmq_le hlogm_le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) (by positivity)
        _ = (1 + 3 * η) * Real.sqrt ρ * (qstar ^ 2 * ((1 / 3 : ℝ) * Real.log S)) := by ring
        _ = (1 + 3 * η) * Real.sqrt ρ * (3 : ℝ) ^ (-(1 : ℝ) / 3) * T3 N := by rw [hq2_logS]; ring
    linarith
  -- Remainder terms ≤ 40 * ℓ * η * T3 N ≤ (ε / 5) * T3 N
  have hrem : Real.log 2 + ((m : ℝ) + 1) * (q : ℝ) + ((q : ℝ) + (m : ℝ)) * (Real.log 2 / (k : ℝ) + Real.log (k : ℝ)) ≤
      40 * (ℓ : ℝ) * η * T3 N := by
    have h20_le : 20 * (ℓ : ℝ) ≤ η * Real.log S := by
      have h := (div_le_iff₀ hlogS_pos).mp hll_le
      have hll_nn : 0 ≤ Real.log (Real.log S) := Real.log_nonneg (by
        have : (20 : ℝ) ≤ Real.log S := by
          calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
            _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
        linarith)
      linarith
    have hinv_logS : 1 / Real.log S ≤ η / (20 * (ℓ : ℝ)) := by
      rw [div_le_div_iff₀ hlogS_pos (by positivity)]; linarith
    have hq2_le : qstar ^ 2 ≤ 3 * T3 N / Real.log S := by
      rw [le_div_iff₀ hlogS_pos]
      have h3m : 3 * (3 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 3 := by
        have h1 : 3 * (3 : ℝ) ^ (-(1 : ℝ) / 3) = (3 : ℝ) ^ ((2 : ℝ) / 3) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (3 : ℝ)]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
        rw [h1]
        calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one 3
      have h3m_T := mul_le_mul_of_nonneg_right h3m hT3_pos.le
      linarith only [hq2_logS, h3m_T]
    have hmq_le_k : ((m : ℝ) + 1) * (q : ℝ) ≤ 4 * (ℓ : ℝ) * qstar ^ 2 := by
      have h1 : (k : ℝ) ≤ 2 * Real.sqrt ρ * qstar ^ 2 := hk_hi
      have h2 : ((m : ℝ) + 1) * (q : ℝ) = (k : ℝ) + 1 := by
        dsimp only [k]; rw [Nat.cast_sub (Nat.mul_pos (by omega) (by omega))]; push_cast; ring
      have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      have hsρ : Real.sqrt ρ ≤ 2 * (ℓ : ℝ) := by
        have : Real.sqrt ρ ≤ Real.sqrt ((2 * (ℓ : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hρ_le_2ℓ, hℓ2R])
        rwa [Real.sqrt_sq (by positivity)] at this
      have hqstar1 : (1 : ℝ) ≤ qstar ^ 2 := by
        have h1' : (1 : ℝ) ≤ qstar := by
          have hqg := (le_max_right _ _).trans hqstar_ge
          have h100 : (1 : ℝ) ≤ 100 * (ℓ : ℝ) / η := by
            rw [le_div_iff₀ hη_pos]; nlinarith only [hℓ2R, hη_le]
          exact h100.trans hqg
        nlinarith only [h1']
      have hsq_pos : 0 ≤ qstar ^ 2 := sq_nonneg qstar
      have h2s : 2 * Real.sqrt ρ ≤ 4 * (ℓ : ℝ) := by linarith only [hsρ]
      -- Wait: 2*sqrt(ρ)*qstar^2 + 1 vs 4*ℓ*qstar^2: use sqrt(ρ) ≤ (3/2)*ℓ? Actually ρ ≤ 2ℓ and ℓ ≥ 2 ⇒ 2ℓ ≤ (3/2 * ℓ)^2 = 9/4 * ℓ^2 since ℓ ≥ 2!
      have hsρ' : Real.sqrt ρ ≤ (3 / 2 : ℝ) * (ℓ : ℝ) := by
        have : Real.sqrt ρ ≤ Real.sqrt (((3 / 2 : ℝ) * (ℓ : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hρ_le_2ℓ, hℓ2R])
        rwa [Real.sqrt_sq (by positivity)] at this
      have h3 : 2 * Real.sqrt ρ * qstar ^ 2 ≤ 3 * (ℓ : ℝ) * qstar ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hsρ']) hsq_pos
      nlinarith only [h1, h2, h3, hqstar1, hℓ2R]
    have hmq_small : ((m : ℝ) + 1) * (q : ℝ) ≤ (ℓ : ℝ) * η * T3 N := by
      have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      calc ((m : ℝ) + 1) * (q : ℝ) ≤ 4 * (ℓ : ℝ) * qstar ^ 2 := hmq_le_k
        _ ≤ 4 * (ℓ : ℝ) * (3 * T3 N / Real.log S) := mul_le_mul_of_nonneg_left hq2_le (by positivity)
        _ = 12 * (ℓ : ℝ) * (1 / Real.log S) * T3 N := by ring
        _ ≤ 12 * (ℓ : ℝ) * (η / (20 * (ℓ : ℝ))) * T3 N :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_logS (by positivity)) hT3_pos.le
        _ ≤ (ℓ : ℝ) * η * T3 N := by
            have hcancel : 12 * (ℓ : ℝ) * (η / (20 * (ℓ : ℝ))) = (12 / 20) * η := by field_simp [hℓpos.ne']
            rw [hcancel]
            exact mul_le_mul_of_nonneg_right (by nlinarith only [hℓ2R, hη_pos]) hT3_pos.le
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log S := by
      have hS_split : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
      have h20 : (20 : ℝ) ≤ Real.log S := by
        calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
          _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
      have hk_le_S : (k : ℝ) ≤ S := by
        refine hk_le_S_bound.trans ?_
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hlogS_pos _)]
        have hbig : 12 * (ℓ : ℝ) ≤ S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3) := by nlinarith only [h20, hr_big, hℓpos]
        have hS23_pos : 0 < S ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hS_pos ((2 : ℝ) / 3)
        calc 12 * (ℓ : ℝ) * S ^ ((2 : ℝ) / 3)
            ≤ (S ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((2 : ℝ) / 3)) * S ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hbig hS23_pos.le
          _ = (S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3)) * (Real.log S) ^ ((2 : ℝ) / 3) := by ring
          _ = S * (Real.log S) ^ ((2 : ℝ) / 3) := by rw [← hS_split]
      exact Real.log_le_log (Nat.cast_pos.mpr hk1) hk_le_S
    have hqm_logk : ((q : ℝ) + (m : ℝ)) * Real.log (k : ℝ) ≤ 20 * (ℓ : ℝ) * η * T3 N := by
      have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      have hqm_le : (q : ℝ) + (m : ℝ) ≤ 4 * (ℓ : ℝ) * qstar := by
        have hq_eq : (q : ℝ) = ρ * qstar := (div_mul_cancel₀ _ hqstar_pos.ne').symm
        have hsρ_lo : 1 / (2 * (ℓ : ℝ)) ≤ Real.sqrt ρ := by
          have h1 : (1 : ℝ) / (4 * (ℓ : ℝ) ^ 2) ≤ ρ := by
            have h1' : (1 : ℝ) / (ℓ : ℝ) ≤ ρ := by rw [div_le_iff₀ hℓpos]; nlinarith only [hℓρ_ge1, hρ_lo]
            refine le_trans ?_ h1'
            rw [div_le_div_iff₀ (by positivity) hℓpos]
            nlinarith only [hℓ2R]
          have h2 := Real.sqrt_le_sqrt h1
          rw [show (1 : ℝ) / (4 * (ℓ : ℝ) ^ 2) = (1 / (2 * (ℓ : ℝ))) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h2
          exact h2
        have hm_le : (m : ℝ) ≤ 2 * (ℓ : ℝ) * qstar := by
          refine hm_hi.trans ?_
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le hρ_pos hρ_lo))]
          calc qstar = 2 * (ℓ : ℝ) * qstar * (1 / (2 * (ℓ : ℝ))) := by field_simp [hℓpos.ne']
            _ ≤ 2 * (ℓ : ℝ) * qstar * Real.sqrt ρ := mul_le_mul_of_nonneg_left hsρ_lo (by positivity)
        have hq_le' : (q : ℝ) ≤ 2 * (ℓ : ℝ) * qstar := by
          rw [hq_eq]; exact mul_le_mul_of_nonneg_right hρ_le_2ℓ hqstar_pos.le
        linarith only [hm_le, hq_le']
      -- qstar * log S ≤ qstar^2 * (log S / qstar) ≤ qstar^2 * (η * log S / (100 ℓ)) ≤ 3 * η * T3 / (100 ℓ)!
      have hqstar_logS : qstar * Real.log S ≤ 3 * η * T3 N := by
        have hq_ge : 100 * (ℓ : ℝ) / η ≤ qstar := (le_max_right _ _).trans hqstar_ge
        have h1 : 1 ≤ η * qstar := by
          have h1' := (div_le_iff₀ hη_pos).mp hq_ge
          nlinarith only [h1', hℓ2R]
        have h2 : qstar * Real.log S ≤ η * (qstar ^ 2 * Real.log S) := by
          have hpos := mul_pos hqstar_pos hlogS_pos
          have := mul_le_mul_of_nonneg_right h1 hpos.le
          linarith only [this, show η * qstar * (qstar * Real.log S) = η * (qstar ^ 2 * Real.log S) by ring]
        have h3 : qstar ^ 2 * Real.log S ≤ 3 * T3 N := (le_div_iff₀ hlogS_pos).mp hq2_le
        have h4 := mul_le_mul_of_nonneg_left h3 hη_pos.le
        linarith only [h2, h4]
      calc ((q : ℝ) + (m : ℝ)) * Real.log (k : ℝ)
          ≤ (4 * (ℓ : ℝ) * qstar) * Real.log S :=
            mul_le_mul hqm_le hlogk_le (Real.log_nonneg (by exact_mod_cast hk1)) (by positivity)
        _ = 4 * (ℓ : ℝ) * (qstar * Real.log S) := by ring
        _ ≤ 4 * (ℓ : ℝ) * (3 * η * T3 N) := mul_le_mul_of_nonneg_left hqstar_logS (by positivity)
        _ ≤ 20 * (ℓ : ℝ) * η * T3 N := by
            have hnn : 0 ≤ (ℓ : ℝ) * η * T3 N := by positivity
            linarith only [hnn]
    have hln2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith only [this]
    have hqm_divk : ((q : ℝ) + (m : ℝ)) * (Real.log 2 / (k : ℝ)) ≤ 2 := by
      have h1 : (q : ℝ) + (m : ℝ) ≤ 2 * (k : ℝ) := by
        have hm_le : m ≤ k := by dsimp only [k]; have : (m + 1) * 2 ≤ (m + 1) * q := Nat.mul_le_mul_left (m + 1) hq2; omega
        exact_mod_cast (by omega : q + m ≤ 2 * k)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      calc ((q : ℝ) + (m : ℝ)) * (Real.log 2 / (k : ℝ)) ≤ ((q : ℝ) + (m : ℝ)) * (1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hln2 hk_pos.le) (by positivity)
        _ = ((q : ℝ) + (m : ℝ)) / (k : ℝ) := by ring
        _ ≤ 2 := (div_le_iff₀ hk_pos).mpr h1
    have h1_le_mq : (1 : ℝ) ≤ ((m : ℝ) + 1) * (q : ℝ) := by
      have : 1 ≤ (m + 1) * q := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hℓηT_nn : 0 ≤ (ℓ : ℝ) * η * T3 N := by positivity
    linarith only [hmq_small, hqm_logk, hln2, hqm_divk, h1_le_mq, hℓηT_nn]
  -- Assemble all terms!
  have hlogr_mul : ((q : ℝ) + (m : ℝ)) * Real.log (r : ℝ) ≤
      ((q : ℝ) + (m : ℝ)) * (S / (k : ℝ)) + ((q : ℝ) + (m : ℝ)) * (Real.log 2 / (k : ℝ) + Real.log (k : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlogr_hi (by positivity : 0 ≤ (q : ℝ) + (m : ℝ))
    have hsp : (S + Real.log 2) / (k : ℝ) = S / (k : ℝ) + Real.log 2 / (k : ℝ) := by ring
    rw [hsp] at h1; linarith only [h1]
  have htot1 : Real.log 2 + ((m : ℝ) + 1) * (q : ℝ) + ((q : ℝ) + (m : ℝ)) * Real.log (r : ℝ) +
      (m : ℝ) * (q : ℝ) * Real.log ((m : ℝ) + 1) ≤
      (((1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) + (1 + 3 * η) * Real.sqrt ρ) * (3 : ℝ) ^ (-(1 : ℝ) / 3) +
        40 * (ℓ : ℝ) * η) * T3 N := by
    linarith only [hlogr_mul, hmain_bound, hrem]
  refine htot1.trans (mul_le_mul_of_nonneg_right ?_ hT3_pos.le)
  have h1_2η : 1 / (1 - 2 * η) ≤ 1 + 4 * η := by rw [div_le_iff₀ (by linarith only [hη_le])]; nlinarith only [hη_pos, hη_le]
  have hcoeff1 : (1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) + (1 + 3 * η) * Real.sqrt ρ ≤
      (1 + 4 * η) * (2 * Real.sqrt ρ + ρ⁻¹) := by
    have hnn1 : 0 ≤ Real.sqrt ρ + ρ⁻¹ := by positivity
    have hnn2 : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
    nlinarith only [h1_2η, hnn1, hnn2, hη_pos]
  have hprod_3 : (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hcell_le : cEllStar ℓ ≤ 4 * (ℓ : ℝ) := by
    unfold cEllStar
    have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    have h1 : (4 / (3 * (ℓ : ℝ))) ^ ((1 : ℝ) / 3) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
      rw [div_le_one (by positivity)]; linarith only [hℓ2R]
    have h2 : (1 : ℝ) ≤ (Real.sqrt (ℓ : ℝ) + 1) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith only [Real.sqrt_nonneg (ℓ : ℝ)]) (by norm_num)
    have h3 : (ℓ : ℝ) + Real.sqrt (ℓ : ℝ) + 1 ≤ 4 * (ℓ : ℝ) := by
      have hs : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) := by
        have hsq := Real.mul_self_sqrt hℓpos.le
        nlinarith only [hsq, Real.sqrt_nonneg (ℓ : ℝ), hℓ2R]
      linarith only [hs, hℓ2R]
    calc (4 / (3 * (ℓ : ℝ))) ^ ((1 : ℝ) / 3) * ((ℓ : ℝ) + Real.sqrt (ℓ : ℝ) + 1) / (Real.sqrt (ℓ : ℝ) + 1) ^ ((2 : ℝ) / 3)
        ≤ 1 * (4 * (ℓ : ℝ)) / 1 := by
          refine div_le_div₀ (by positivity) (mul_le_mul h1 h3 (by positivity) (by norm_num)) (by norm_num) h2
      _ = 4 * (ℓ : ℝ) := by ring
  have hη_ε : 100 * (ℓ : ℝ) * η ≤ ε := by
    have h1 : η ≤ ε / (200 * (ℓ : ℝ)) := min_le_left _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * (ℓ : ℝ))).mp h1
    linarith only [h2, hε]
  have h3m_nn : 0 ≤ (3 : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
  calc ((1 / (1 - 2 * η)) * (Real.sqrt ρ + ρ⁻¹) + (1 + 3 * η) * Real.sqrt ρ) * (3 : ℝ) ^ (-(1 : ℝ) / 3) +
        40 * (ℓ : ℝ) * η
      ≤ ((1 + 4 * η) * (2 * Real.sqrt ρ + ρ⁻¹)) * (3 : ℝ) ^ (-(1 : ℝ) / 3) + 40 * (ℓ : ℝ) * η :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff1 h3m_nn) le_rfl
    _ ≤ ((1 + 4 * η) * ((1 + η) * ((3 : ℝ) ^ ((1 : ℝ) / 3) * cEllStar ℓ))) * (3 : ℝ) ^ (-(1 : ℝ) / 3) + 40 * (ℓ : ℝ) * η :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf_ρ (by linarith only [hη_pos] : 0 ≤ 1 + 4 * η)) h3m_nn) le_rfl
    _ = (1 + 4 * η) * (1 + η) * cEllStar ℓ + 40 * (ℓ : ℝ) * η := by
        have h3c : ((3 : ℝ) ^ ((1 : ℝ) / 3) * cEllStar ℓ) * (3 : ℝ) ^ (-(1 : ℝ) / 3) = cEllStar ℓ := by
          rw [mul_right_comm, hprod_3, one_mul]
        calc ((1 + 4 * η) * ((1 + η) * ((3 : ℝ) ^ ((1 : ℝ) / 3) * cEllStar ℓ))) * (3 : ℝ) ^ (-(1 : ℝ) / 3) + 40 * (ℓ : ℝ) * η
            = (1 + 4 * η) * (1 + η) * (((3 : ℝ) ^ ((1 : ℝ) / 3) * cEllStar ℓ) * (3 : ℝ) ^ (-(1 : ℝ) / 3)) + 40 * (ℓ : ℝ) * η := by ring
          _ = (1 + 4 * η) * (1 + η) * cEllStar ℓ + 40 * (ℓ : ℝ) * η := by rw [h3c]
    _ ≤ cEllStar ℓ + 6 * η * (4 * (ℓ : ℝ)) + 40 * (ℓ : ℝ) * η := by
        have hc_nn : 0 ≤ cEllStar ℓ := by unfold cEllStar; positivity
        have h15 : (1 + 4 * η) * (1 + η) ≤ 1 + 6 * η := by nlinarith only [hη_pos, hη_le]
        have hmul1 : (1 + 4 * η) * (1 + η) * cEllStar ℓ ≤ (1 + 6 * η) * cEllStar ℓ :=
          mul_le_mul_of_nonneg_right h15 hc_nn
        have hmul2 : 6 * η * cEllStar ℓ ≤ 6 * η * (4 * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hcell_le (by linarith only [hη_pos])
        linarith only [hmul1, hmul2]
    _ ≤ cEllStar ℓ + ε := by
        have hℓη_nn : 0 ≤ (ℓ : ℝ) * η := by positivity
        linarith only [hη_ε, hℓη_nn]


/-- Translate a hybrid product upper bound into the minrank and capacity ratio bounds. -/
theorem theta_ratios_of_product_le (hLovasz : LovaszComplementBounds) (hHA : HaemersAlonBounds)
    {V F : Type} [Fintype V] [Nonempty V] [Field F]
    (H : SimpleGraph V) (d : ℝ)
    (hbound : lovaszTheta Hᶜ * (minrank F H : ℝ) ≤ Real.exp d) :
    (Fintype.card V : ℝ) * Real.exp (-d) ≤ lovaszTheta H / (minrank F H : ℝ) ∧
    lovaszTheta H / (minrank F H : ℝ) ≤ lovaszTheta H / shannonCapacity H := by
  let N : ℝ := Fintype.card V
  let q : ℝ := lovaszTheta Hᶜ
  let B : ℝ := minrank F H
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hCapacity : 0 < shannonCapacity H :=
    zero_lt_one.trans_le (InfoTheory.Known.one_le_shannonCapacity H)
  have hΘB : shannonCapacity H ≤ B := hHA.shannon_le_minrank F H
  have hB : 0 < B := hCapacity.trans_le hΘB
  have hθG : 0 ≤ lovaszTheta H :=
    (by positivity : 0 ≤ (indepNumber H : ℝ)).trans (InfoTheory.Known.indepNumber_le_lovaszTheta H)
  have hq : 0 < q := by
    have hα : (1 : ℝ) ≤ (indepNumber Hᶜ : ℝ) := by
      exact_mod_cast InfoTheory.Known.one_le_indepNumber Hᶜ
    exact zero_lt_one.trans_le (hα.trans (InfoTheory.Known.indepNumber_le_lovaszTheta Hᶜ))
  have hden : 0 < q * B := mul_pos hq hB
  refine ⟨?_, div_le_div_of_nonneg_left hθG hCapacity hΘB⟩
  calc
    N * Real.exp (-d) = N / Real.exp d := by rw [Real.exp_neg, div_eq_mul_inv]
    _ ≤ N / (q * B) := div_le_div_of_nonneg_left hN hden hbound
    _ ≤ (lovaszTheta H * q) / (q * B) :=
      div_le_div_of_nonneg_right (hLovasz.general_prod H) hden.le
    _ = lovaszTheta H / B := by field_simp [hq.ne', hB.ne'] <;> ring

/-- The all-`N` witness in Theorem 3(a), with the ratios stated in the manuscript. -/
theorem explicit_gap_all_N_with_ratios (hJSDP : JohnsonSchemeSDP) (hHA : HaemersAlonBounds)
    (hPNT : PNTPrimeChoice) (hLovasz : LovaszComplementBounds) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (p r : ℕ) (_ : Fact (Nat.Prime p)) (W : Finset (JohnsonVertex r (p ^ 2 - 1))),
        2 * (p ^ 2 - 1) ≤ r ∧ W.card = N ∧
        let H := inducedSubgraph (modIntGraph r (p ^ 2 - 1) p) W
        let d := ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 N
        lovaszTheta Hᶜ * shannonCapacity H ≤ lovaszTheta Hᶜ * (minrank (ZMod p) H : ℝ) ∧
        lovaszTheta Hᶜ * (minrank (ZMod p) H : ℝ) ≤ Real.exp d ∧
        (N : ℝ) * Real.exp (-d) ≤ lovaszTheta H / (minrank (ZMod p) H : ℝ) ∧
        lovaszTheta H / (minrank (ZMod p) H : ℝ) ≤ lovaszTheta H / shannonCapacity H := by
  intro ε hε
  obtain ⟨N₀, h⟩ := explicit_gap_all_N hJSDP hHA hPNT ε hε
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  obtain ⟨p, r, hp, W, hr, hW, hcap, hprod⟩ := h N ((le_max_left _ _).trans hN)
  have hNpos : 0 < N := le_trans (le_max_right _ _) hN
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rwa [hW] : 0 < W.card)
  let : Nonempty {v : JohnsonVertex r (p ^ 2 - 1) // v ∈ W} := ⟨⟨v, hv⟩⟩
  have hratios := theta_ratios_of_product_le hLovasz hHA _ _ hprod
  rw [Fintype.card_coe, hW] at hratios
  exact ⟨p, r, hp, W, hr, hW, hcap, hprod, hratios⟩

/-- The fixed-field witness in Theorem 3(b), with its ratio bound. -/
theorem explicit_gap_fixed_field_with_ratio (hJSDP : JohnsonSchemeSDP)
    (hHA : HaemersAlonBounds) (hLovasz : LovaszComplementBounds)
    (ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (a m r : ℕ) (W : Finset (JohnsonVertex r ((m + 1) * ℓ ^ a - 1))),
        1 ≤ a ∧ 1 ≤ m ∧ 2 * ((m + 1) * ℓ ^ a - 1) ≤ r ∧ W.card = N ∧
        let H := inducedSubgraph (modIntGraph r ((m + 1) * ℓ ^ a - 1) (ℓ ^ a)) W
        let d := (cEllStar ℓ + ε) * T3 N
        lovaszTheta Hᶜ * (minrank (ZMod ℓ) H : ℝ) ≤ Real.exp d ∧
          (N : ℝ) * Real.exp (-d) ≤ lovaszTheta H / (minrank (ZMod ℓ) H : ℝ) := by
  intro ε hε
  obtain ⟨N₀, h⟩ := explicit_gap_fixed_field hJSDP hHA ℓ ε hε
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  obtain ⟨a, m, r, W, ha, hm, hr, hW, hprod⟩ := h N ((le_max_left _ _).trans hN)
  have hNpos : 0 < N := le_trans (le_max_right _ _) hN
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rwa [hW] : 0 < W.card)
  let : Nonempty {v : JohnsonVertex r ((m + 1) * ℓ ^ a - 1) // v ∈ W} := ⟨⟨v, hv⟩⟩
  have hratios := (theta_ratios_of_product_le hLovasz hHA _ _ hprod).1
  rw [Fintype.card_coe, hW] at hratios
  exact ⟨a, m, r, W, ha, hm, hr, hW, hprod, hratios⟩


/-- The printed all-large-`N` ratio with the numerical constant over the binary field. -/
theorem explicit_gap_binary_ratio (hJSDP : JohnsonSchemeSDP) (hHA : HaemersAlonBounds)
    (hLovasz : LovaszComplementBounds) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (a m r : ℕ) (W : Finset (JohnsonVertex r ((m + 1) * 2 ^ a - 1))),
        1 ≤ a ∧ 1 ≤ m ∧ 2 * ((m + 1) * 2 ^ a - 1) ≤ r ∧ W.card = N ∧
        let H := inducedSubgraph (modIntGraph r ((m + 1) * 2 ^ a - 1) (2 ^ a)) W
        (N : ℝ) * Real.exp (-((2.142755 + ε) * T3 N)) ≤
          lovaszTheta H / (minrank (ZMod 2) H : ℝ) := by
  intro ε hε
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨N₀, h⟩ := explicit_gap_fixed_field_with_ratio hJSDP hHA hLovasz 2 ε hε
  refine ⟨max N₀ 10, fun N hN => ?_⟩
  obtain ⟨a, m, r, W, ha, hm, hr, hW, _, hratio⟩ := h N ((le_max_left _ _).trans hN)
  have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right N₀ 10).trans hN
  have hLog : 1 ≤ Real.log (N : ℝ) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hT : 0 ≤ T3 N := by
    unfold T3
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hLog) _)
  have hCoeff : (cEllStar 2 + ε) * T3 N ≤ (2.142755 + ε) * T3 N :=
    mul_le_mul_of_nonneg_right (by linarith [cEllStar_two_lt]) hT
  have hExp := Real.exp_le_exp.mpr (neg_le_neg hCoeff)
  exact ⟨a, m, r, W, ha, hm, hr, hW, (mul_le_mul_of_nonneg_left hExp (Nat.cast_nonneg N)).trans hratio⟩

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in [``theta_ratios_of_product_le, ``explicit_gap_all_N_with_ratios,
      ``explicit_gap_fixed_field_with_ratio, ``explicit_gap_binary_ratio,
      ``cEllStar_two_lt, ``sharp_gap_constant_lt] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
