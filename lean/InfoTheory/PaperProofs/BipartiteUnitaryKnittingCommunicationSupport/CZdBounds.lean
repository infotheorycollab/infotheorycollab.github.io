import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Basic
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.WQEnvelopeAndCZ3
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Theorem 4 (Sharp All-d Lower Bounds and Product-Unitary `ℓ₁` Norm for `CZ_d`)

Proves all analytical parts of Theorem 4 (`thm:czd_lower`):
- `czd_chain_lower_bound`: General M\"obius–Chebyshev chain certificate via Lemma 1 giving
  `3 + α - α² / (1 - x₂) ≤ γ_LO(CZ_d)` for any `d ≥ 4` and valid chain `(α, x)`.
- `thm_czd_uniform_sqrt2`: For all `d ≥ 4`, `6 - 2√2 ≤ γ_LO(CZ_d)` and `3.171572 ≤ 6 - 2√2`.
- `thm_czd_uniform_16_5`: For all `d ≥ 6`, `16/5 ≤ γ_LO(CZ_d)`.
- `thm_czd_chebyshev`: For all `d ≥ 4`,
  `(5 + √2)/2 - (√2/2) / ((√2 + 1)^(d - 1) + 1) ≤ γ_LO(CZ_d)`,
  and the asymptotic limit `(5 + √2)/2 ≥ 3.207106`.
- `thm_czd_overlap_bound`: For all `d ≥ 2` and all product unitaries `V ⊗ W`,
  `‖⟨CZ_d, V ⊗ W⟩_HS‖ ≤ (d sin(π / (2d)))⁻¹`.
- `thm_czd_nu1_exact` & `thm_czd_extent_bounds`: For all `d ≥ 2`,
  `ν₁(CZ_d) = d sin(π / (2d))`,
  `(3/2) d² sin²(π / (2d)) ≤ ξ_HL(CZ_d) ≤ (2d² - d) sin²(π / (2d))`,
  `ξ_HL(CZ_2) = 3`, and for all `d ≥ 3`, `27/8 ≤ ξ_HL(CZ_d)`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

section GeneralChainCertificate

/-- Primitive `d`-th root of unity `ω_d = exp(2πi / d)`. -/
noncomputable def omegaD (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

lemma omegaD_pow_d {d : ℕ} (hd : 0 < d) : omegaD d ^ d = 1 := by
  dsimp only [omegaD]
  rw [← Complex.exp_nat_mul]
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  have h : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hdne]
  rw [h, Complex.exp_two_pi_mul_I]

lemma omegaD_star_mul_self (d : ℕ) : star (omegaD d) * omegaD d = 1 := by
  dsimp only [omegaD]
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : (starRingEnd ℂ) (2 * Real.pi * Complex.I / (d : ℂ)) +
      2 * Real.pi * Complex.I / (d : ℂ) = 0 := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    ring
  rw [h0, Complex.exp_zero]

lemma omegaD_pow_mod {d : ℕ} (hd : 0 < d) (n : ℕ) : omegaD d ^ (n % d) = omegaD d ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, omegaD_pow_d hd, one_pow, one_mul]

/-- Character table on `ZMod d`: `χ_d c x = ω_d^(c.val * x.val)`. -/
noncomputable def charZMod (d : ℕ) [NeZero d] (c x : ZMod d) : ℂ :=
  omegaD d ^ (c.val * x.val)

lemma charZMod_mul {d : ℕ} [NeZero d] (c₁ c₂ x : ZMod d) :
    charZMod d (c₁ + c₂) x = charZMod d c₁ x * charZMod d c₂ x := by
  have hd : 0 < d := NeZero.pos d
  simp only [charZMod, ← pow_add, ZMod.val_add]
  rw [← omegaD_pow_mod hd ((c₁.val + c₂.val) % d * x.val),
      ← omegaD_pow_mod hd (c₁.val * x.val + c₂.val * x.val)]
  congr 1
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← add_mul]

lemma charZMod_neg {d : ℕ} [NeZero d] (c x : ZMod d) :
    charZMod d (-c) x = star (charZMod d c x) := by
  have hd : 0 < d := NeZero.pos d
  have hunit : charZMod d c x * star (charZMod d c x) = 1 := by
    simp only [charZMod, star_pow, ← mul_pow, mul_comm (omegaD d), omegaD_star_mul_self, one_pow]
  have hadd : charZMod d c x * charZMod d (-c) x = 1 := by
    rw [← charZMod_mul, add_neg_cancel]
    simp [charZMod]
  have hne : charZMod d c x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hunit; exact zero_ne_one hunit
  exact mul_left_cancel₀ hne (hadd.trans hunit.symm)

lemma charZMod_zero {d : ℕ} [NeZero d] (x : ZMod d) : charZMod d 0 x = 1 := by
  simp [charZMod]

lemma charZMod_orth {d : ℕ} [NeZero d] (c : ZMod d) :
    (∑ x : ZMod d, charZMod d c x) = if c = 0 then (Fintype.card (ZMod d) : ℂ) else 0 := by
  have hd : 0 < d := NeZero.pos d
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  by_cases hc : c = 0
  · subst hc
    simp [charZMod]
  · simp only [hc, ↓reduceIte]
    let ζ : ℂ := omegaD d ^ c.val
    have hsum : (∑ x : ZMod d, charZMod d c x) = ∑ n ∈ Finset.range d, ζ ^ n := by
      refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr x.val_lt) ?_ ?_ ?_
      · intro x₁ _ x₂ _ h; exact ZMod.val_injective d h
      · intro n hn
        exact ⟨(n : ZMod d), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩
      · intro x _; simp [charZMod, ζ, pow_mul]
    rw [hsum]
    have hζd : ζ ^ d = 1 := by
      dsimp only [ζ]; rw [← pow_mul, mul_comm, pow_mul, omegaD_pow_d hd, one_pow]
    have hζne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ, omegaD] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul := congr_arg (fun z => z * (d : ℂ)) hn
      have hdiv : (c.val : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) * (d : ℂ) =
          (c.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hdne]
      rw [hdiv] at hmul
      have hfact : 2 * Real.pi * Complex.I * (c.val : ℂ) =
          2 * Real.pi * Complex.I * ((n : ℂ) * (d : ℂ)) := by linear_combination hmul
      have hint : (c.val : ℤ) = n * (d : ℤ) := by
        have hc' : (((c.val : ℤ) : ℂ)) = (((n * (d : ℤ) : ℤ) : ℂ)) := by
          push_cast; exact mul_left_cancel₀ h2piI hfact
        exact Int.cast_injective hc'
      have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h0 => hc (ZMod.val_injective d (by simpa using h0))
      have hc_lt : c.val < d := c.val_lt
      have hn0 : n = 0 := by nlinarith [show (0 : ℤ) < (d : ℤ) by omega]
      subst hn0; omega
    rw [geom_sum_eq hζne, hζd, sub_self, zero_div]

/-- Helper: any diagonal matrix with nonnegative real entries is PSD. -/
lemma diagonal_nonneg_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (Matrix.diagonal fun i => (v i : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  · simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.star_apply]
    have hcalc : ∑ i : ι, star (x i) * ∑ j : ι, (if i = j then (v i : ℂ) else 0) * x j =
        ∑ i : ι, ((v i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Complex.ofReal_mul]
        calc star (x i) * ((v i : ℂ) * x i)
            = (v i : ℂ) * (star (x i) * x i) := by ring
          _ = (v i : ℂ) * (‖x i‖ ^ 2 : ℂ) := by rw [complex_star_mul_self]
          _ = (v i : ℂ) * ((‖x i‖ ^ 2 : ℝ) : ℂ) := by norm_cast
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hcalc]
    have hnn : (0 : ℝ) ≤ ∑ i : ι, v i * ‖x i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _)
    rw [← Complex.ofReal_sum]
    exact_mod_cast hnn

private lemma czd_Q_subunital_bound (d' : ℕ) (hd : 4 ≤ d' + 1)
    (q : Fin 2 → Fin (d' + 1) → ℝ) (α : ℝ)
    (hq_nn : ∀ j c, 0 ≤ q j c)
    (hq_sum : ∀ c, q 0 c + q 1 c ≤ ((d' + 1 : ℕ) : ℝ)⁻¹)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ (2 * ((d' + 1 : ℕ) : ℝ))⁻¹)
    (CA : Matrix (Fin 2) (Fin 2) ℂ) (CB : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℂ)
    (hCA_psd : CA.PosSemidef) (hCA_sub : ∀ a, (CA a a).re ≤ 1)
    (hCB_psd : CB.PosSemidef) (hCB_sub : ∀ b, (CB b b).re ≤ 1)
    (FGd : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℂ)
    (QF : Matrix (Fin 2 × Fin (d' + 1)) (Fin 2 × Fin (d' + 1)) ℂ)
    (hFGd : ∀ x c, FGd x c = (((Real.sqrt ((d' + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * omegaD (d' + 1) ^ (c.val * x.val))
    (hQF : ∀ j k c c', QF (j, c) (k, c') =
      if j = k then (if c = c' then (q j c : ℂ) else 0)
      else (if (c'.val : ZMod (d' + 1)) = (c.val : ZMod (d' + 1)) + (k.val : ZMod (d' + 1)) - (j.val : ZMod (d' + 1))
        then (α : ℂ) else 0)) :
    ((kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FGd * QF * (kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FGd)ᴴ) *
      kron CA CB).trace.re ≤ 1 := by
  let UF := kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FGd
  haveI : NeZero (d' + 1) := ⟨by omega⟩
  have hcard : Fintype.card (ZMod (d' + 1)) = d' + 1 := ZMod.card (d' + 1)
  let CB_z : Matrix (ZMod (d' + 1)) (ZMod (d' + 1)) ℂ := CB
  have hCB_z_psd : CB_z.PosSemidef := hCB_psd
  have hlem := lem_wq_extreme_envelope (G := ZMod (d' + 1)) (r := 2) (by norm_num)
    (charZMod (d' + 1)) (charZMod_mul (d := d' + 1)) (charZMod_neg (d := d' + 1))
    (charZMod_zero (d := d' + 1)) (charZMod_orth (d := d' + 1)) ![0, 1]
    (by
      haveI : Fact (1 < d' + 1) := ⟨by omega⟩
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have h10 : (1 : ZMod (d' + 1)) = 0 := hij.symm
        have hv := congr_arg ZMod.val h10
        rw [ZMod.val_one, ZMod.val_zero] at hv; omega
      · exfalso
        have h10 : (1 : ZMod (d' + 1)) = 0 := hij
        have hv := congr_arg ZMod.val h10
        rw [ZMod.val_one, ZMod.val_zero] at hv; omega
      · rfl)
    q α hq_nn
    (by intro c; rw [Fin.sum_univ_two, hcard]; exact hq_sum c)
    hα_nn (by rw [hcard]; exact hα_le)
    CA CB_z hCA_psd hCA_sub hCB_z_psd hCB_sub
  dsimp only at hlem
  let FG_z : Matrix (ZMod (d' + 1)) (ZMod (d' + 1)) ℂ := Matrix.of fun (x c : ZMod (d' + 1)) =>
    (((Real.sqrt (Fintype.card (ZMod (d' + 1)) : ℝ))⁻¹ : ℝ) : ℂ) * charZMod (d' + 1) c x
  let QF_z : Matrix (Fin 2 × ZMod (d' + 1)) (Fin 2 × ZMod (d' + 1)) ℂ :=
    Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
      if j = k then (if c = c' then (q j c : ℂ) else 0)
      else (if c' = c + (![0, 1] : Fin 2 → ZMod (d' + 1)) k - (![0, 1] : Fin 2 → ZMod (d' + 1)) j
        then (α : ℂ) else 0)
  have hFG_eq : FGd = FG_z := by
    ext x c
    rw [hFGd x c]
    change (((Real.sqrt ((d' + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * omegaD (d' + 1) ^ (c.val * x.val) =
      (((Real.sqrt (Fintype.card (ZMod (d' + 1)) : ℝ))⁻¹ : ℝ) : ℂ) * charZMod (d' + 1) c x
    rw [hcard]
    simp only [charZMod, omegaD, ← Complex.exp_nat_mul]
    rfl
  have hQeq : QF = QF_z := by
    ext ⟨j, c⟩ ⟨k, c'⟩
    rw [hQF j k c c']
    let cz : ZMod (d' + 1) := c
    let c'z : ZMod (d' + 1) := c'
    change (if j = k then (if c = c' then (q j c : ℂ) else 0)
      else (if (c'.val : ZMod (d' + 1)) = (c.val : ZMod (d' + 1)) + (k.val : ZMod (d' + 1)) - (j.val : ZMod (d' + 1))
        then (α : ℂ) else 0)) =
      (if j = k then (if c = c' then (q j c : ℂ) else 0)
      else (if c'z = cz + (![0, 1] : Fin 2 → ZMod (d' + 1)) k - (![0, 1] : Fin 2 → ZMod (d' + 1)) j
        then (α : ℂ) else 0))
    have hc : ((c.val : ℕ) : ZMod (d' + 1)) = cz :=
      ZMod.natCast_zmod_val (n := d' + 1) cz
    have hc' : ((c'.val : ℕ) : ZMod (d' + 1)) = c'z :=
      ZMod.natCast_zmod_val (n := d' + 1) c'z
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, add_zero, sub_zero, hc, hc']
  have hsum_eq : ∀ (f g : Fin 2 × Fin (d' + 1) → ℂ), (∀ x, f x = g x) →
      (∑ x : Fin 2 × Fin (d' + 1), f x) = ∑ x : Fin 2 × ZMod (d' + 1), g x := by
    intro f g hfg
    exact Finset.sum_congr (by ext x; exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
      (fun x _ => hfg x)
  have hmul_eq : ∀ (A B : Matrix (Fin 2 × Fin (d' + 1)) (Fin 2 × Fin (d' + 1)) ℂ)
      (A' B' : Matrix (Fin 2 × ZMod (d' + 1)) (Fin 2 × ZMod (d' + 1)) ℂ),
      (∀ p q, A p q = A' p q) → (∀ p q, B p q = B' p q) →
      ∀ p q, (A * B) p q = (A' * B') p q := by
    intro A B A' B' hA hB p q
    simp only [Matrix.mul_apply]
    exact hsum_eq _ _ (fun r => by rw [hA p r, hB r q])
  have hUF_entry : ∀ p q, UF p q = (kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FG_z) p q := by
    intro ⟨i, x⟩ ⟨j, c⟩
    dsimp only [UF, kron, Matrix.of_apply]
    rw [congr_fun (congr_fun hFG_eq x) c]; rfl
  have hUFh_entry : ∀ p q, UFᴴ p q = (kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FG_zᴴ) p q := by
    intro ⟨i, x⟩ ⟨j, c⟩
    change star ((if j = i then (1 : ℂ) else 0) * FGd c x) =
      (if i = j then (1 : ℂ) else 0) * star (FG_z c x)
    by_cases hij : j = i
    · subst hij; simp [congr_fun (congr_fun hFG_eq c) x]
    · simp [hij, Ne.symm hij]
  have hQF_entry : ∀ p q, QF p q = QF_z p q := fun p q => congr_fun (congr_fun hQeq p) q
  have hM1 := hmul_eq UF QF _ _ hUF_entry hQF_entry
  have hM2 := hmul_eq (UF * QF) UFᴴ _ _ hM1 hUFh_entry
  have hM3 := hmul_eq (UF * QF * UFᴴ) (kron CA CB) _ (kron CA CB_z) hM2 (fun _ _ => rfl)
  have htr : ((UF * QF * UFᴴ) * kron CA CB).trace =
      ((kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FG_z * QF_z *
        kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FG_zᴴ) * kron CA CB_z).trace := by
    simp only [Matrix.trace, Matrix.diag]
    exact hsum_eq _ _ (fun p => hM3 p p)
  rw [htr]
  exact hlem

private noncomputable def czdQF_s (d' : ℕ) (α : ℝ) (x : ℕ → ℝ) :
    Matrix (Fin 2 × Fin (d' + 1)) (Fin 2 × Fin (d' + 1)) ℂ :=
  let d : ℕ := d' + 1
  let b0 : ℝ := (1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2))
  let a0 : ℝ := 1 - b0
  let q_scaled : Fin 2 → Fin d → ℝ := fun j k =>
    if j = 0 then (if k.val = 0 then a0 else if k.val = 1 then b0 else 1 - x k.val)
    else (if k.val = 0 then b0 else if k.val = 1 then a0 else x k.val)
  Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j = k then (if c = c' then (q_scaled j c : ℂ) else 0)
    else (if (c'.val : ZMod d) = (c.val : ZMod d) + (k.val : ZMod d) - (j.val : ZMod d) then (α : ℂ) else 0)

private noncomputable def czdWF_s (d' : ℕ) (α : ℝ) (x : ℕ → ℝ) :
    Matrix (Fin 2 × Fin (d' + 1)) (Fin 2 × Fin (d' + 1)) ℂ :=
  let d : ℕ := d' + 1
  let b0 : ℝ := (1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2))
  let a0 : ℝ := 1 - b0
  let w0 : ℝ := α + 2 * b0
  Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j = k then
      if c = c' then
        if j = 0 then
          if c.val = 0 then (a0 : ℂ)
          else if c.val = 1 then (-b0 : ℂ)
          else if c.val = 2 then ((1 - x 2 : ℝ) : ℂ)
          else 0
        else
          if c.val = 0 then (-b0 : ℂ)
          else if c.val = 1 then (a0 : ℂ)
          else if c.val = d - 1 then ((1 - x 2 : ℝ) : ℂ)
          else 0
      else 0
    else
      if (j = 0 ∧ c.val = 0 ∧ k = 1 ∧ c'.val = 1) ∨ (j = 1 ∧ c.val = 1 ∧ k = 0 ∧ c'.val = 0) then (w0 : ℂ)
      else if (j = 0 ∧ c.val = 1 ∧ k = 1 ∧ c'.val = 2) ∨ (j = 1 ∧ c.val = 2 ∧ k = 0 ∧ c'.val = 1) then (α : ℂ)
      else if (j = 0 ∧ c.val = d - 1 ∧ k = 1 ∧ c'.val = 0) ∨ (j = 1 ∧ c.val = 0 ∧ k = 0 ∧ c'.val = d - 1) then (α : ℂ)
      else 0

set_option maxHeartbeats 1600000 in
/-- Unscaled Fourier-basis PSD witnesses `(P1_s, R1_s, P2_s, R2_s)` for the Möbius–Chebyshev chain. -/
private lemma czd_chain_witness_decomp
    (d' : ℕ) (hd : 4 ≤ d' + 1)
    (α : ℝ) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    (x : ℕ → ℝ)
    (hx_pos : ∀ k, 2 ≤ k → k ≤ d' + 1 - 1 → 0 < x k)
    (hx_lt1 : ∀ k, 2 ≤ k → k ≤ d' + 1 - 1 → x k < 1)
    (hx_chain : ∀ k, 2 ≤ k → k ≤ d' + 1 - 2 → α ^ 2 ≤ x k * (1 - x (k + 1)))
    (hx_sym : ∀ k, 2 ≤ k → k ≤ d' + 1 - 1 → x (d' + 1 + 1 - k) = 1 - x k)
    (hb0_pos : 0 < (1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2))) :
    ∃ P1_s R1_s P2_s R2_s : Matrix (Fin 2 × Fin (d' + 1)) (Fin 2 × Fin (d' + 1)) ℂ,
      P1_s.PosSemidef ∧ R1_s.PosSemidef ∧ P2_s.PosSemidef ∧ R2_s.PosSemidef ∧
      czdQF_s d' α x + czdWF_s d' α x = P1_s + partialTransposeA R1_s ∧
      czdQF_s d' α x - czdWF_s d' α x = P2_s + partialTransposeA R2_s := by
  let d : ℕ := d' + 1
  let b0 : ℝ := (1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2))
  let a0 : ℝ := 1 - b0
  let w0 : ℝ := α + 2 * b0
  let q_scaled : Fin 2 → Fin d → ℝ := fun j k =>
    if j = 0 then (if k.val = 0 then a0 else if k.val = 1 then b0 else 1 - x k.val)
    else (if k.val = 0 then b0 else if k.val = 1 then a0 else x k.val)
  let QF_s : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j = k then (if c = c' then (q_scaled j c : ℂ) else 0)
    else (if (c'.val : ZMod d) = (c.val : ZMod d) + (k.val : ZMod d) - (j.val : ZMod d) then (α : ℂ) else 0)
  let WF_s : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j = k then
      if c = c' then
        if j = 0 then
          if c.val = 0 then (a0 : ℂ)
          else if c.val = 1 then (-b0 : ℂ)
          else if c.val = 2 then ((1 - x 2 : ℝ) : ℂ)
          else 0
        else
          if c.val = 0 then (-b0 : ℂ)
          else if c.val = 1 then (a0 : ℂ)
          else if c.val = d - 1 then ((1 - x 2 : ℝ) : ℂ)
          else 0
      else 0
    else
      if (j = 0 ∧ c.val = 0 ∧ k = 1 ∧ c'.val = 1) ∨ (j = 1 ∧ c.val = 1 ∧ k = 0 ∧ c'.val = 0) then (w0 : ℂ)
      else if (j = 0 ∧ c.val = 1 ∧ k = 1 ∧ c'.val = 2) ∨ (j = 1 ∧ c.val = 2 ∧ k = 0 ∧ c'.val = 1) then (α : ℂ)
      else if (j = 0 ∧ c.val = d - 1 ∧ k = 1 ∧ c'.val = 0) ∨ (j = 1 ∧ c.val = 0 ∧ k = 0 ∧ c'.val = d - 1) then (α : ℂ)
      else 0
  change ∃ P1_s R1_s P2_s R2_s : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ,
    P1_s.PosSemidef ∧ R1_s.PosSemidef ∧ P2_s.PosSemidef ∧ R2_s.PosSemidef ∧
    QF_s + WF_s = P1_s + partialTransposeA R1_s ∧
    QF_s - WF_s = P2_s + partialTransposeA R2_s
  haveI : NeZero d := ⟨by omega⟩
  have hx2_lt1 : x 2 < 1 := hx_lt1 2 le_rfl (by omega)
  have h1mx2_pos : 0 < 1 - x 2 := sub_pos.mpr hx2_lt1
  have hb0' : 0 < b0 := hb0_pos
  have hw0' : 0 < w0 := by dsimp only [w0]; linarith
  -- Explicit PSD witnesses P1_s, R1_s, R2_s (unscaled; we will add nonnegative diagonal slacks D1, D2)
  let vP1 : Fin 2 × Fin d → ℂ := fun ⟨j, c⟩ =>
    if (j = 0 ∧ c.val = 0) ∨ (j = 1 ∧ c.val = 1) then 1 else 0
  let vR2tgt : Fin 2 × Fin d → ℂ := fun ⟨j, c⟩ =>
    if j = 0 ∧ c.val = 1 then 1 else if j = 1 ∧ c.val = 0 then -1 else 0
  let vR1sp1 : Fin 2 × Fin d → ℂ := fun ⟨j, c⟩ =>
    if j = 0 ∧ c.val = 0 then (2 * α : ℂ)
    else if j = 1 ∧ c.val = d - 1 then ((2 * (1 - x 2) : ℝ) : ℂ)
    else 0
  let vR1sp2 : Fin 2 × Fin d → ℂ := fun ⟨j, c⟩ =>
    if j = 0 ∧ c.val = 2 then ((2 * (1 - x 2) : ℝ) : ℂ)
    else if j = 1 ∧ c.val = 1 then (2 * α : ℂ)
    else 0
  let vRch : ℕ → Fin 2 × Fin d → ℂ := fun m ⟨j, c⟩ =>
    if j = 1 ∧ c.val = m then ((Real.sqrt (x m) : ℝ) : ℂ)
    else if j = 0 ∧ c.val = m + 1 then (((α / Real.sqrt (x m) : ℝ)) : ℂ)
    else 0
  -- Construct Rch opaquely so `whnf` never unfolds the chain sum inside D1/D2
  obtain ⟨Rch, hRch_psd, hRch_entry⟩ :
      ∃ Rch : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ,
      Rch.PosSemidef ∧
      ∀ (j k : Fin 2) (c c' : Fin d),
      partialTransposeA Rch (j, c) (k, c') =
      if j = k then
        if c = c' then
          if j = 1 ∧ 2 ≤ c.val ∧ c.val ≤ d - 2 then (x c.val : ℂ)
          else if j = 0 ∧ 3 ≤ c.val ∧ c.val ≤ d - 1 then ((α ^ 2 / x (c.val - 1) : ℝ) : ℂ)
          else 0
        else 0
      else
        if (j = 0 ∧ k = 1 ∧ 2 ≤ c.val ∧ c.val ≤ d - 2 ∧ c'.val = c.val + 1) ∨
           (j = 1 ∧ k = 0 ∧ 2 ≤ c'.val ∧ c'.val ≤ d - 2 ∧ c.val = c'.val + 1) then (α : ℂ)
        else 0 := by
    let Rch : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
      ∑ m ∈ Finset.Icc 2 (d - 2), ketbra (vRch m)
    refine ⟨Rch, posSemidef_sum _ _ fun m _ => ketbra_posSemidef _, ?_⟩
    intro j k c c'
    simp only [partialTransposeA, Rch, Matrix.of_apply, Matrix.sum_apply, ketbra, vecOuter, vRch]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      by_cases hcc : c = c'
      · subst hcc
        simp only [↓reduceIte]
        fin_cases j
        · -- j = 0: only m = c.val - 1 contributes if 3 ≤ c.val ≤ d - 1
          by_cases hc : 3 ≤ c.val ∧ c.val ≤ d - 1
          · simp only [Fin.zero_eta, Fin.isValue, false_and, ↓reduceIte, hc, and_self]
            rw [Finset.sum_eq_single (c.val - 1)]
            · have hm_pos : 0 < x (c.val - 1) := hx_pos (c.val - 1) (by omega) (by omega)
              have hc1 : c.val - 1 + 1 = c.val := by omega
              simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, false_and, hc1, and_self,
                ↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
              congr 1
              rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hm_pos), sq]
            · intro m hm hne
              have hm1 : ¬ c.val = m + 1 := by
                have := Finset.mem_Icc.mp hm; omega
              simp [hm1]
            · intro hnot
              exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
          · simp only [Fin.zero_eta, Fin.isValue, false_and, ↓reduceIte, hc, and_false]
            refine Finset.sum_eq_zero fun m hm => ?_
            have := Finset.mem_Icc.mp hm
            have hm1 : ¬ c.val = m + 1 := by omega
            simp [hm1]
        · -- j = 1: only m = c.val contributes if 2 ≤ c.val ≤ d - 2
          by_cases hc : 2 ≤ c.val ∧ c.val ≤ d - 2
          · simp only [Fin.mk_one, Fin.isValue, true_and, hc, ↓reduceIte]
            rw [Finset.sum_eq_single c.val]
            · have hm_pos : 0 < x c.val := hx_pos c.val hc.1 (by omega)
              simp only [Fin.mk_one, Fin.isValue, and_self, ↓reduceIte,
                Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                Real.mul_self_sqrt (le_of_lt hm_pos)]
            · intro m _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd (Finset.mem_Icc.mpr hc) hnot
          · simp only [Fin.mk_one, Fin.isValue, true_and, hc, ↓reduceIte, false_and]
            refine Finset.sum_eq_zero fun m hm => ?_
            have := Finset.mem_Icc.mp hm
            have hne : c.val ≠ m := by omega
            simp [hne]
      · simp only [hcc, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hne : c.val ≠ c'.val := fun hv => hcc (Fin.ext hv)
        fin_cases j <;> simp <;> omega
    · -- j ≠ k
      simp only [hjk, ↓reduceIte]
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · -- j = 0, k = 1: partialTransposeA puts (1, c) and (0, c'), so m = c.val and c'.val = m + 1
        by_cases hcond : 2 ≤ c.val ∧ c.val ≤ d - 2 ∧ c'.val = c.val + 1
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, true_and, hcond, true_or, ↓reduceIte]
          rw [Finset.sum_eq_single c.val]
          · have hm_pos : 0 < x c.val := hx_pos c.val hcond.1 (by omega)
            have hsqrt_ne : Real.sqrt (x c.val) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
            simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Fin.reduceEq, false_and,
              hcond.2.2, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
              ← Complex.ofReal_mul]
            congr 1; field_simp [hsqrt_ne]
          · intro m _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hcond.1, hcond.2.1⟩) hnot
        · have hcond' : ¬ ((true ∧ true ∧ 2 ≤ c.val ∧ c.val ≤ d - 2 ∧ c'.val = c.val + 1) ∨
              (false ∧ false ∧ 2 ≤ c'.val ∧ c'.val ≤ d - 2 ∧ c.val = c'.val + 1)) := by
            simpa using hcond
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hcond, and_self, true_and, false_and,
            or_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun m hm => ?_
          have := Finset.mem_Icc.mp hm
          by_cases h1 : c.val = m
          · have h2 : c'.val ≠ m + 1 := by omega
            simp [h1, h2]
          · simp [h1]
      · -- j = 1, k = 0: partialTransposeA puts (0, c) and (1, c'), so m = c'.val and c.val = m + 1
        by_cases hcond : 2 ≤ c'.val ∧ c'.val ≤ d - 2 ∧ c.val = c'.val + 1
        · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, true_and, hcond, or_true, ↓reduceIte]
          rw [Finset.sum_eq_single c'.val]
          · have hm_pos : 0 < x c'.val := hx_pos c'.val hcond.1 (by omega)
            have hsqrt_ne : Real.sqrt (x c'.val) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, false_and,
              hcond.2.2, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
              ← Complex.ofReal_mul]
            congr 1; field_simp [hsqrt_ne]
          · intro m _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hcond.1, hcond.2.1⟩) hnot
        · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, hcond, and_self, true_and, false_and,
            false_or, ↓reduceIte]
          refine Finset.sum_eq_zero fun m hm => ?_
          have := Finset.mem_Icc.mp hm
          by_cases h1 : c'.val = m
          · have h2 : c.val ≠ m + 1 := by omega
            simp [h1, h2]
          · simp [h1]
      · exact absurd rfl hjk
  let P1_core : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := (((α + w0 : ℝ) : ℂ)) • ketbra vP1
  let R1_s : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
    ((((2 * (1 - x 2))⁻¹ : ℝ) : ℂ)) • (ketbra vR1sp1 + ketbra vR1sp2) + Rch
  let R2_s : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
    (((2 * b0 : ℝ) : ℂ)) • ketbra vR2tgt + Rch
  -- Helper: modular shift equivalence for ZMod d
  have hmod_shift : ∀ (c c' : Fin d),
      ((c'.val : ZMod d) = (c.val : ZMod d) + 1) ↔
        (c.val < d - 1 ∧ c'.val = c.val + 1) ∨ (c.val = d - 1 ∧ c'.val = 0) := by
    intro c c'
    constructor
    · intro h
      by_cases hlt : c.val < d - 1
      · left
        refine ⟨hlt, ?_⟩
        have h1 : ((c'.val : ℕ) : ZMod d) = (((c.val + 1 : ℕ) : ZMod d)) := by push_cast; exact h
        have hv1 := ZMod.val_natCast_of_lt c'.isLt
        have hv2 := ZMod.val_natCast_of_lt (show c.val + 1 < d by omega)
        rw [← hv1, h1, hv2]
      · right
        have hc : c.val = d - 1 := by omega
        refine ⟨hc, ?_⟩
        have h1 : ((c'.val : ℕ) : ZMod d) = ((d : ℕ) : ZMod d) := by
          rw [h, hc]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ d)]; ring
        rw [ZMod.natCast_self] at h1
        have hv1 := ZMod.val_natCast_of_lt c'.isLt
        rw [← hv1, h1]; simp
    · rintro (⟨hlt, heq⟩ | ⟨hc, hc'⟩)
      · rw [heq]; push_cast; rfl
      · rw [hc, hc']; simp only [Nat.cast_zero]
        have : ((d - 1 : ℕ) : ZMod d) + 1 = ((d : ℕ) : ZMod d) := by
          rw [Nat.cast_sub (by omega : 1 ≤ d)]; ring
        rw [this, ZMod.natCast_self]
  -- Residual diagonal slacks D1, D2 constructed opaquely so `whnf` never unfolds them
  have hD1_exists : ∃ D1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ,
      D1.PosSemidef ∧ D1 = QF_s + WF_s - (P1_core + partialTransposeA R1_s) := by
    let D1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := QF_s + WF_s - (P1_core + partialTransposeA R1_s)
    refine ⟨D1, ?_, rfl⟩
    have hdiag : D1 = Matrix.diagonal fun p : Fin 2 × Fin d => ((D1 p p).re : ℂ) := by
      ext ⟨j, c⟩ ⟨k, c'⟩
      by_cases hEq : (j, c) = (k, c')
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp only [Matrix.diagonal_apply_eq]
        -- All diagonal terms are real!
        have him : (D1 (j, c) (j, c)).im = 0 := by
          have hQF_im : (QF_s (j, c) (j, c)).im = 0 := by simp [QF_s]
          have hWF_im : (WF_s (j, c) (j, c)).im = 0 := by
            dsimp only [WF_s]; simp only [Matrix.of_apply, ↓reduceIte]; split_ifs <;> simp
          have hP1_im : (P1_core (j, c) (j, c)).im = 0 := by
            have hvP1_im : (vP1 (j, c)).im = 0 := by
              dsimp only [vP1]; split_ifs <;> simp
            simp only [P1_core, Matrix.smul_apply, ketbra, vecOuter, Matrix.of_apply, smul_eq_mul,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
              Complex.conj_im, hvP1_im, mul_zero, zero_mul, add_zero, neg_zero]
          have hR1_im : (partialTransposeA R1_s (j, c) (j, c)).im = 0 := by
            have h1 : (ketbra vR1sp1 (j, c) (j, c)).im = 0 := by
              have hvi : (vR1sp1 (j, c)).im = 0 := by dsimp only [vR1sp1]; split_ifs <;> simp
              simp [ketbra, vecOuter, Complex.mul_im, Complex.star_def, hvi]
            have h2 : (ketbra vR1sp2 (j, c) (j, c)).im = 0 := by
              have hvi : (vR1sp2 (j, c)).im = 0 := by dsimp only [vR1sp2]; split_ifs <;> simp
              simp [ketbra, vecOuter, Complex.mul_im, Complex.star_def, hvi]
            have h3 : (partialTransposeA Rch (j, c) (j, c)).im = 0 := by
              have h := hRch_entry j j c c
              rw [h]; split_ifs <;> simp [Complex.mul_im, sq]
            have h3' : (Rch (j, c) (j, c)).im = 0 := by simpa [partialTransposeA] using h3
            have hR1_eq : partialTransposeA R1_s (j, c) (j, c) =
                (((2 * (1 - x 2))⁻¹ : ℝ) : ℂ) * (ketbra vR1sp1 (j, c) (j, c) + ketbra vR1sp2 (j, c) (j, c)) +
                Rch (j, c) (j, c) := by
              simp only [R1_s, partialTransposeA, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
                smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub,
                Complex.ofReal_one, Complex.ofReal_ofNat]
            rw [hR1_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.add_im, h1, h2, h3']
            ring
          simp only [D1, Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im,
            hQF_im, hWF_im, hP1_im, hR1_im, add_zero, sub_zero, zero_sub]
        have hre_im := Complex.re_add_im (D1 (j, c) (j, c))
        rw [him, Complex.ofReal_zero, zero_mul, add_zero] at hre_im
        exact hre_im.symm
      · simp only [Matrix.diagonal_apply_ne _ hEq]
        -- Off-diagonal entry of D1 is 0!
        simp only [D1, Matrix.sub_apply, Matrix.add_apply, QF_s, WF_s, P1_core, R1_s,
          partialTransposeA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ketbra, vecOuter,
          vP1, vR1sp1, vR1sp2]
        have hRch_pt := hRch_entry j k c c'
        simp only [partialTransposeA, Matrix.of_apply] at hRch_pt
        rw [hRch_pt]
        by_cases hjk : j = k
        · subst hjk
          have hcc : c ≠ c' := fun h => hEq (by rw [h])
          have hcc_val : c.val ≠ c'.val := fun h => hcc (Fin.ext h)
          fin_cases j
          · have hRch0 : (if (0 : Fin 2) = 1 ∧ 2 ≤ c.val ∧ c.val ≤ d - 2 then
                if c = c' then ((x c.val : ℝ) : ℂ) else 0
              else if (0 : Fin 2) = 0 ∧ 3 ≤ c.val ∧ c.val ≤ d - 1 then
                if c = c' then (((α ^ 2 / x (c.val - 1) : ℝ)) : ℂ) else 0
              else if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 ∧ 2 ≤ c.val ∧ c.val ≤ d - 2 ∧ c'.val = c.val + 1 then (α : ℂ)
              else if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 0 ∧ 2 ≤ c'.val ∧ c'.val ≤ d - 2 ∧ c.val = c'.val + 1 then (α : ℂ)
              else 0) = 0 := by simp [hcc]
            simp only [Fin.zero_eta, Fin.isValue, hcc, ↓reduceIte, add_zero, zero_add, sub_zero,
              zero_sub, mul_zero, zero_mul, false_and, and_false, hRch0]
            by_cases hc0 : c.val = 0
            · by_cases hc'2 : c'.val = 2
              · simp [hc0, hc'2, show (0 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega,
                  Complex.star_def, Complex.conj_ofReal]
              · simp [hc0, hc'2, show (0 : ℕ) ≠ 2 by omega, show c'.val ≠ 0 by omega]
            · by_cases hc2 : c.val = 2
              · by_cases hc'0 : c'.val = 0
                · simp [hc2, hc'0, show (2 : ℕ) ≠ 0 by omega, show (0 : ℕ) ≠ 2 by omega,
                    Complex.star_def, Complex.conj_ofReal]
                · simp [hc2, hc'0, show (2 : ℕ) ≠ 0 by omega, show c'.val ≠ 2 by omega]
              · simp [hc0, hc2]
          · simp only [Fin.mk_one, Fin.isValue, hcc, ↓reduceIte, add_zero, zero_add, sub_zero,
              zero_sub, mul_zero, zero_mul, false_and, and_false, Fin.one_eq_zero_iff]
            by_cases hc1 : c.val = 1
            · by_cases hc'd : c'.val = d - 1
              · simp [hc1, hc'd, show (1 : ℕ) ≠ d - 1 by omega, show d - 1 ≠ 1 by omega,
                  Complex.star_def, Complex.conj_ofReal]
              · simp [hc1, hc'd, show (1 : ℕ) ≠ d - 1 by omega, show c'.val ≠ 1 by omega]
            · by_cases hcd : c.val = d - 1
              · by_cases hc'1 : c'.val = 1
                · simp [hcd, hc'1, show d - 1 ≠ 1 by omega, show (1 : ℕ) ≠ d - 1 by omega,
                    Complex.star_def, Complex.conj_ofReal]
                · simp [hcd, hc'1, show d - 1 ≠ 1 by omega, show c'.val ≠ d - 1 by omega]
              · simp [hc1, hcd]
        · fin_cases j <;> fin_cases k
          · exact absurd rfl hjk
          · -- j = 0, k = 1: shift is c' = c + 1 mod d
            have hsh := hmod_shift c c'
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one,
              Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, Nat.cast_zero, Nat.cast_one, sub_zero,
              ↓reduceIte, false_and, and_false, true_and, and_true, false_or, or_false] at hsh ⊢
            by_cases hc0 : c.val = 0 ∧ c'.val = 1
            · have hms : (c'.val : ZMod d) = (c.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, by omega⟩)
              simp only [hms, ↓reduceIte]
              simp only [hc0.1, hc0.2, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega,
                show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ d - 1 by omega, show (1 : ℕ) ≠ 0 by omega,
                show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 0) by omega,
                false_and, and_false, true_and, and_true, or_false, false_or, or_true, true_or,
                zero_mul, mul_zero, add_zero, zero_add, sub_zero,
                Complex.star_def, Complex.conj_ofReal, star_neg, star_one, mul_one, one_mul, mul_neg]
              dsimp only [w0]; push_cast; ring
            · by_cases hc1 : c.val = 1 ∧ c'.val = 2
              · have hms : (c'.val : ZMod d) = (c.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, by omega⟩)
                have hne2 : (2 * (1 - x 2) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by linarith : 0 < 2 * (1 - x 2))
                have hne1 : (1 - (x 2 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt h1mx2_pos
                simp only [hms, ↓reduceIte]
                simp only [hc1.1, hc1.2, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
                  show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ d - 1 by omega, show (2 : ℕ) ≠ 0 by omega,
                  show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 1) by omega,
                  false_and, and_false, true_and, and_true, or_false, false_or, or_true, true_or,
                  zero_mul, mul_zero, add_zero, zero_add, sub_zero,
                  Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal]
                push_cast; field_simp [hne2, hne1]; ring
              · by_cases hcd : c.val = d - 1 ∧ c'.val = 0
                · have hms : (c'.val : ZMod d) = (c.val : ZMod d) + 1 := hsh.mpr (Or.inr hcd)
                  have hne2 : (2 * (1 - x 2) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by linarith : 0 < 2 * (1 - x 2))
                  have hne1 : (1 - (x 2 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt h1mx2_pos
                  simp only [hms, ↓reduceIte]
                  simp only [hcd.1, hcd.2, ↓reduceIte, show d - 1 ≠ 0 by omega,
                    show d - 1 ≠ 1 by omega, show d - 1 ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega,
                    show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ d - 1 by omega,
                    show ¬ (d - 1 ≤ d - 2) by omega, false_and, and_false, true_and, and_true,
                    or_false, false_or, or_true, true_or, zero_mul,
                    mul_zero, add_zero, zero_add, sub_zero, Complex.star_def, map_mul, map_ofNat,
                    Complex.conj_ofReal]
                  push_cast; field_simp [hne2, hne1]; ring
                · by_cases hch : 2 ≤ c.val ∧ c.val ≤ d - 2 ∧ c'.val = c.val + 1
                  · have hms : (c'.val : ZMod d) = (c.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, hch.2.2⟩)
                    simp only [hms, hch.1, hch.2.1, hch.2.2, ↓reduceIte, show c.val ≠ 0 by omega,
                      show c.val ≠ 1 by omega, show c.val ≠ d - 1 by omega, show c'.val ≠ 0 by omega,
                      show c'.val ≠ 1 by omega, show c'.val ≠ 2 by omega, false_and, and_false,
                      and_true, true_and, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
                    push_cast; simp
                  · have hnms : (c'.val : ZMod d) ≠ (c.val : ZMod d) + 1 := by
                      intro hm
                      rcases hsh.mp hm with ⟨hlt, heq⟩ | ⟨h1, h2⟩
                      · by_cases hc_val0 : c.val = 0
                        · exact hc0 ⟨hc_val0, by omega⟩
                        · by_cases hc_val1 : c.val = 1
                          · exact hc1 ⟨hc_val1, by omega⟩
                          · exact hch ⟨by omega, by omega, heq⟩
                      · exact hcd ⟨h1, h2⟩
                    have hn1 : ¬ (c.val = 0 ∧ c'.val = 1) := hc0
                    have hn2 : ¬ (c.val = 1 ∧ c'.val = 2) := hc1
                    have hn3 : ¬ (c.val = d - 1 ∧ c'.val = 0) := hcd
                    have hn4 : ¬ (2 ≤ c.val ∧ c.val ≤ d - 2 ∧ c'.val = c.val + 1) := hch
                    simp only [hnms, hn1, hn2, hn3, ↓reduceIte, false_and, and_false, zero_mul,
                      mul_zero, add_zero, zero_add, sub_zero]
                    have h1 : (if c.val = 0 then (1 : ℂ) else 0) * star (if c'.val = 1 then 1 else 0) = 0 := by
                      by_cases h : c.val = 0
                      · simp [h, show c'.val ≠ 1 from fun h' => hn1 ⟨h, h'⟩]
                      · simp [h]
                    have h2 : (if c.val = 1 then (2 * α : ℂ) else 0) * star (if c'.val = 2 then (((2 * (1 - x 2) : ℝ) : ℂ)) else 0) = 0 := by
                      by_cases h : c.val = 1
                      · simp [h, show c'.val ≠ 2 from fun h' => hn2 ⟨h, h'⟩]
                      · simp [h]
                    have h3 : (if c.val = d - 1 then (((2 * (1 - x 2) : ℝ) : ℂ)) else 0) * star (if c'.val = 0 then (2 * α : ℂ) else 0) = 0 := by
                      by_cases h : c.val = d - 1
                      · simp [h, show c'.val ≠ 0 from fun h' => hn3 ⟨h, h'⟩]
                      · simp [h]
                    have h4 : (if 2 ≤ c.val ∧ c.val ≤ d - 2 ∧ c'.val = c.val + 1 then (α : ℂ) else 0) = 0 :=
                      if_neg hn4
                    simp only [hc0, hc1, hcd, ↓reduceIte, h1, h2, h3, h4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
          · -- j = 1, k = 0: shift is c = c' + 1 mod d (symmetric!)
            have hsh := hmod_shift c' c
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one,
              Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, Nat.cast_zero, Nat.cast_one, add_zero,
              ↓reduceIte, false_and, and_false, true_and, and_true, false_or, or_false]
            have hsh' : ((c'.val : ZMod d) = (c.val : ZMod d) - 1) ↔
                ((c.val : ZMod d) = (c'.val : ZMod d) + 1) := by
              constructor <;> intro h <;> linear_combination -h
            simp only [hsh']
            by_cases hc0 : c.val = 1 ∧ c'.val = 0
            · have hms : (c.val : ZMod d) = (c'.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, by omega⟩)
              simp only [hms, ↓reduceIte]
              simp only [hc0.1, hc0.2, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
                show (1 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega,
                show (0 : ℕ) ≠ d - 1 by omega, show (1 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 0) by omega,
                false_and, and_false, true_and, and_true, or_false, false_or, or_true, true_or,
                zero_mul, mul_zero, add_zero, zero_add, sub_zero,
                Complex.star_def, Complex.conj_ofReal, star_neg, star_one, mul_one, one_mul, mul_neg]
              dsimp only [w0]; push_cast; ring
            · by_cases hc1 : c.val = 2 ∧ c'.val = 1
              · have hms : (c.val : ZMod d) = (c'.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, by omega⟩)
                have hne2 : (2 * (1 - x 2) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by linarith : 0 < 2 * (1 - x 2))
                have hne1 : (1 - (x 2 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt h1mx2_pos
                simp only [hms, ↓reduceIte]
                simp only [hc1.1, hc1.2, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega,
                  show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ d - 1 by omega, show (1 : ℕ) ≠ 0 by omega,
                  show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 1) by omega,
                  false_and, and_false, true_and, and_true, or_false, false_or, or_true, true_or,
                  zero_mul, mul_zero, add_zero, zero_add, sub_zero,
                  Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal]
                push_cast; field_simp [hne2, hne1]; ring
              · by_cases hcd : c.val = 0 ∧ c'.val = d - 1
                · have hms : (c.val : ZMod d) = (c'.val : ZMod d) + 1 := hsh.mpr (Or.inr ⟨hcd.2, hcd.1⟩)
                  have hne2 : (2 * (1 - x 2) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by linarith : 0 < 2 * (1 - x 2))
                  have hne1 : (1 - (x 2 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt h1mx2_pos
                  simp only [hms, ↓reduceIte]
                  simp only [hcd.1, hcd.2, ↓reduceIte, show d - 1 ≠ 0 by omega,
                    show d - 1 ≠ 1 by omega, show d - 1 ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega,
                    show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ d - 1 by omega,
                    show ¬ (d - 1 ≤ d - 2) by omega, false_and, and_false, true_and, and_true,
                    or_false, false_or, or_true, true_or, zero_mul,
                    mul_zero, add_zero, zero_add, sub_zero, Complex.star_def, map_mul, map_ofNat,
                    Complex.conj_ofReal]
                  push_cast; field_simp [hne2, hne1]; ring
                · by_cases hch : 2 ≤ c'.val ∧ c'.val ≤ d - 2 ∧ c.val = c'.val + 1
                  · have hms : (c.val : ZMod d) = (c'.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, hch.2.2⟩)
                    simp only [hms, hch.1, hch.2.1, hch.2.2, ↓reduceIte, show c'.val ≠ 0 by omega,
                      show c'.val ≠ 1 by omega, show c'.val ≠ d - 1 by omega, show c.val ≠ 0 by omega,
                      show c.val ≠ 1 by omega, show c.val ≠ 2 by omega, false_and, and_false,
                      and_true, true_and, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
                    push_cast; simp
                  · have hnms : (c.val : ZMod d) ≠ (c'.val : ZMod d) + 1 := by
                      intro hm
                      rcases hsh.mp hm with ⟨hlt, heq⟩ | ⟨h1, h2⟩
                      · by_cases hc_val0 : c'.val = 0
                        · exact hc0 ⟨by omega, hc_val0⟩
                        · by_cases hc_val1 : c'.val = 1
                          · exact hc1 ⟨by omega, hc_val1⟩
                          · exact hch ⟨by omega, by omega, heq⟩
                      · exact hcd ⟨h2, h1⟩
                    simp only [hnms, ↓reduceIte, false_and, and_false, zero_mul, mul_zero,
                      add_zero, zero_add, sub_zero]
                    have h1 : (if c.val = 1 then (1 : ℂ) else 0) * star (if c'.val = 0 then (1 : ℂ) else 0) = 0 := by
                      by_cases h : c.val = 1
                      · simp [h, show c'.val ≠ 0 from fun h' => hc0 ⟨h, h'⟩]
                      · simp [h]
                    have h2 : (if c.val = 2 then (((2 * (1 - x 2) : ℝ) : ℂ)) else 0) * star (if c'.val = 1 then (2 * α : ℂ) else 0) = 0 := by
                      by_cases h : c.val = 2
                      · simp [h, show c'.val ≠ 1 from fun h' => hc1 ⟨h, h'⟩]
                      · simp [h]
                    have h3 : (if c.val = 0 then (2 * α : ℂ) else 0) * star (if c'.val = d - 1 then (((2 * (1 - x 2) : ℝ) : ℂ)) else 0) = 0 := by
                      by_cases h : c.val = 0
                      · simp [h, show c'.val ≠ d - 1 from fun h' => hcd ⟨h, h'⟩]
                      · simp [h]
                    have h4 : (if 2 ≤ c'.val ∧ c'.val ≤ d - 2 ∧ c.val = c'.val + 1 then (α : ℂ) else 0) = 0 :=
                      if_neg hch
                    simp only [hc0, hc1, hcd, ↓reduceIte, h1, h2, h3, h4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
          · exact absurd rfl hjk
    rw [hdiag]
    apply diagonal_nonneg_posSemidef
    rintro ⟨j, c⟩
    have hRch_diag : ∀ j c, Rch (j, c) (j, c) =
        if j = 1 ∧ 2 ≤ c.val ∧ c.val ≤ d - 2 then ((x c.val : ℝ) : ℂ)
        else if j = 0 ∧ 3 ≤ c.val ∧ c.val ≤ d - 1 then (((α ^ 2 / x (c.val - 1) : ℝ)) : ℂ)
        else 0 := by
      intro j c
      have h := hRch_entry j j c c
      simp only [partialTransposeA, Matrix.of_apply, ↓reduceIte] at h
      exact h
    simp only [D1, Matrix.sub_apply, Matrix.add_apply, QF_s, WF_s, P1_core, R1_s,
      partialTransposeA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ketbra, vecOuter,
      vP1, vR1sp1, vR1sp2, hRch_diag, q_scaled]
    have h1mx2_ne : 1 - x 2 ≠ 0 := ne_of_gt h1mx2_pos
    fin_cases j
    · -- j = 0: check c = 0, c = 1, c = 2, 3 ≤ c ≤ d - 1
      simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
        false_and, and_false, true_and, and_true, or_false]
      by_cases hc0 : c.val = 0
      · simp only [Fin.zero_eta, Fin.isValue, hc0, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega,
          show (0 : ℕ) ≠ 2 by omega, show ¬ (3 ≤ 0) by omega, false_and, and_false, or_false,
          zero_mul, mul_zero, add_zero, zero_add, sub_zero, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
          Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, map_one]
        dsimp only [a0, w0, b0]
        field_simp [h1mx2_ne]; linarith
      · by_cases hc1 : c.val = 1
        · simp only [Fin.zero_eta, Fin.isValue, hc1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
            show (1 : ℕ) ≠ 2 by omega, show ¬ (3 ≤ 1) by omega, false_and, and_false, or_false,
            zero_mul, mul_zero, add_zero, zero_add, sub_zero, Complex.sub_re, Complex.add_re,
            Complex.ofReal_re, Complex.neg_re]
          linarith
        · by_cases hc2 : c.val = 2
          · simp only [Fin.zero_eta, Fin.isValue, hc2, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega,
              show (2 : ℕ) ≠ 1 by omega, show ¬ (3 ≤ 2) by omega, false_and, and_false, or_false,
              zero_mul, mul_zero, add_zero, zero_add, sub_zero, Complex.star_def,
              Complex.conj_ofReal, Complex.sub_re, Complex.add_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im]
            field_simp [h1mx2_ne]; linarith
          · have hc3 : 3 ≤ c.val ∧ c.val ≤ d - 1 := ⟨by omega, by omega⟩
            simp only [Fin.zero_eta, Fin.isValue, hc0, hc1, hc2, hc3, ↓reduceIte, false_and,
              and_false, and_self, or_false, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
              Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.zero_re]
            have hch := hx_chain (c.val - 1) (by omega) (by omega)
            have hx_p : 0 < x (c.val - 1) := hx_pos (c.val - 1) (by omega) (by omega)
            have hc1' : c.val - 1 + 1 = c.val := by omega
            rw [hc1'] at hch
            have hdiv : α ^ 2 / x (c.val - 1) ≤ 1 - x c.val := (div_le_iff₀ hx_p).mpr (by linarith)
            linarith
    · -- j = 1: check c = 0, c = 1, 2 ≤ c ≤ d - 2, c = d - 1
      simp only [Fin.mk_one, Fin.isValue, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ↓reduceIte,
        false_and, and_false, true_and, and_true, or_false]
      by_cases hc0 : c.val = 0
      · simp only [Fin.mk_one, Fin.isValue, hc0, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega,
          show (0 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 0) by omega, false_and, and_false, or_false,
          zero_mul, mul_zero, add_zero, zero_add, sub_zero, Complex.sub_re, Complex.add_re,
          Complex.ofReal_re, Complex.neg_re]
        linarith
      · by_cases hc1 : c.val = 1
        · simp only [Fin.mk_one, Fin.isValue, hc1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
            show (1 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 1) by omega, false_and, and_false,
            or_false, false_or, or_true, true_or, zero_mul, mul_zero, add_zero, zero_add, sub_zero, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
            ← Complex.ofReal_sub, Complex.sub_re, Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, map_one]
          dsimp only [a0, w0, b0]
          field_simp [h1mx2_ne]; nlinarith
        · by_cases hcd : c.val = d - 1
          · simp only [Fin.mk_one, Fin.isValue, hcd, ↓reduceIte, show d - 1 ≠ 0 by omega,
              show d - 1 ≠ 1 by omega, show ¬ (d - 1 ≤ d - 2) by omega, false_and, and_false,
              or_false, zero_mul, mul_zero, add_zero, zero_add, sub_zero, Complex.star_def,
              Complex.conj_ofReal, Complex.sub_re, Complex.add_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im]
            have hsym := hx_sym 2 le_rfl (by omega)
            have hsub : d + 1 - 2 = d - 1 := by omega
            rw [hsub] at hsym
            rw [hsym]
            field_simp [h1mx2_ne]; linarith
          · have hc2 : 2 ≤ c.val ∧ c.val ≤ d - 2 := ⟨by omega, by omega⟩
            simp only [Fin.mk_one, Fin.isValue, hc0, hc1, hcd, hc2, ↓reduceIte, false_and,
              and_false, and_self, or_false, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
              Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.zero_re]
            linarith
  obtain ⟨D1, hD1_psd, hD1_def⟩ := hD1_exists
  have hD2_exists : ∃ D2 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ,
      D2.PosSemidef ∧ D2 = QF_s - WF_s - partialTransposeA R2_s := by
    let D2 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := QF_s - WF_s - partialTransposeA R2_s
    refine ⟨D2, ?_, rfl⟩
    have hdiag : D2 = Matrix.diagonal fun p : Fin 2 × Fin d => ((D2 p p).re : ℂ) := by
      ext ⟨j, c⟩ ⟨k, c'⟩
      by_cases hEq : (j, c) = (k, c')
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp only [Matrix.diagonal_apply_eq]
        have him : (D2 (j, c) (j, c)).im = 0 := by
          have hQF_im : (QF_s (j, c) (j, c)).im = 0 := by simp [QF_s]
          have hWF_im : (WF_s (j, c) (j, c)).im = 0 := by
            dsimp only [WF_s]; simp only [Matrix.of_apply, ↓reduceIte]; split_ifs <;> simp
          have hR2_im : (partialTransposeA R2_s (j, c) (j, c)).im = 0 := by
            have h1 : (ketbra vR2tgt (j, c) (j, c)).im = 0 := by
              have hvi : (vR2tgt (j, c)).im = 0 := by dsimp only [vR2tgt]; split_ifs <;> simp
              simp [ketbra, vecOuter, Complex.mul_im, Complex.star_def, hvi]
            have h3 : (Rch (j, c) (j, c)).im = 0 := by
              have h := hRch_entry j j c c
              simp only [partialTransposeA, Matrix.of_apply] at h
              rw [h]; split_ifs <;> simp [Complex.mul_im, sq]
            simp only [R2_s, partialTransposeA, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
              smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]
            rw [h1, h3]; ring
          simp only [D2, Matrix.sub_apply, Complex.sub_im, hQF_im, hWF_im, hR2_im, sub_zero]
        have hre_im := Complex.re_add_im (D2 (j, c) (j, c))
        rw [him, Complex.ofReal_zero, zero_mul, add_zero] at hre_im
        exact hre_im.symm
      · simp only [Matrix.diagonal_apply_ne _ hEq]
        simp only [D2, Matrix.sub_apply, Matrix.add_apply, QF_s, WF_s, R2_s,
          partialTransposeA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ketbra, vecOuter,
          vR2tgt]
        have hRch_pt := hRch_entry j k c c'
        simp only [partialTransposeA, Matrix.of_apply] at hRch_pt
        rw [hRch_pt]
        by_cases hjk : j = k
        · subst hjk
          have hcc : c ≠ c' := fun h => hEq (by rw [h])
          have hcc_val : c.val ≠ c'.val := fun h => hcc (Fin.ext h)
          fin_cases j
          · dsimp only
            simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, hcc, ↓reduceIte, add_zero, zero_add,
              sub_zero, zero_sub, mul_zero, zero_mul, false_and, and_false, or_false, false_or]
            by_cases hc0 : c.val = 0
            · simp [hc0, show c'.val ≠ 0 by omega]
            · simp [hc0]; intro h1 h2; exfalso; exact hcc_val (by omega)
          · dsimp only
            simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, Ne.symm Fin.zero_ne_one, hcc, ↓reduceIte,
              add_zero, zero_add, sub_zero, zero_sub, mul_zero, zero_mul, false_and, and_false,
              or_false, false_or]
            by_cases hc1 : c.val = 1
            · simp [hc1, show c'.val ≠ 1 by omega]
            · by_cases hc0 : c.val = 0
              · simp [hc0, hc1, show c'.val ≠ 0 by omega]
              · simp [hc0, hc1]
        · fin_cases j <;> fin_cases k
          · exact absurd rfl hjk
          · have hsh := hmod_shift c c'
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one,
              Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, Nat.cast_zero, Nat.cast_one, sub_zero,
              ↓reduceIte, false_and, and_false, true_and, and_true, false_or, or_false] at hsh ⊢
            by_cases hc0 : c.val = 0 ∧ c'.val = 1
            · have hms : (c'.val : ZMod d) = (c.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, by omega⟩)
              simp only [hms, ↓reduceIte]
              simp only [hc0.1, hc0.2, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega,
                show (0 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 0) by omega, false_and, and_false,
                true_and, and_true, or_false, false_or, or_true, true_or, zero_mul, mul_zero,
                add_zero, zero_add, sub_zero, Complex.star_def, Complex.conj_ofReal,
                star_neg, star_one, mul_one, one_mul, mul_neg]
              dsimp only [w0]; push_cast; ring
            · by_cases hc1 : c.val = 1 ∧ c'.val = 2
              · have hms : (c'.val : ZMod d) = (c.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, by omega⟩)
                simp only [hms, ↓reduceIte]
                simp [hc1.1, hc1.2, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ d - 1 by omega,
                  show ¬ (2 ≤ 1) by omega]
              · by_cases hcd : c.val = d - 1 ∧ c'.val = 0
                · have hms : (c'.val : ZMod d) = (c.val : ZMod d) + 1 := hsh.mpr (Or.inr hcd)
                  simp only [hms, ↓reduceIte]
                  simp [hcd.1, hcd.2, show d - 1 ≠ 0 by omega, show d - 1 ≠ 1 by omega,
                    show ¬ (d - 1 ≤ d - 2) by omega]
                · by_cases hch : 2 ≤ c.val ∧ c.val ≤ d - 2 ∧ c'.val = c.val + 1
                  · have hms : (c'.val : ZMod d) = (c.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, hch.2.2⟩)
                    simp only [hms, hch.1, hch.2.1, hch.2.2, ↓reduceIte, show c.val ≠ 0 by omega,
                      show c.val ≠ 1 by omega, show c.val ≠ d - 1 by omega, show c'.val ≠ 0 by omega,
                      show c'.val ≠ 1 by omega, false_and, and_false, and_true, true_and,
                      zero_mul, mul_zero, add_zero, zero_add, sub_zero]
                    push_cast; simp
                  · have hnms : (c'.val : ZMod d) ≠ (c.val : ZMod d) + 1 := by
                      intro hm
                      rcases hsh.mp hm with ⟨hlt, heq⟩ | ⟨h1, h2⟩
                      · by_cases hc_val0 : c.val = 0
                        · exact hc0 ⟨hc_val0, by omega⟩
                        · by_cases hc_val1 : c.val = 1
                          · exact hc1 ⟨hc_val1, by omega⟩
                          · exact hch ⟨by omega, by omega, heq⟩
                      · exact hcd ⟨h1, h2⟩
                    simp only [hnms, ↓reduceIte, false_and, and_false, zero_mul, mul_zero,
                      add_zero, zero_add, sub_zero]
                    have h1 : (if c.val = 0 then (-1 : ℂ) else 0) * star (if c'.val = 1 then (1 : ℂ) else 0) = 0 := by
                      by_cases h : c.val = 0
                      · simp [h, show c'.val ≠ 1 from fun h' => hc0 ⟨h, h'⟩]
                      · simp [h]
                    have h4 : (if 2 ≤ c.val ∧ c.val ≤ d - 2 ∧ c'.val = c.val + 1 then (α : ℂ) else 0) = 0 :=
                      if_neg hch
                    simp only [hc0, hc1, hcd, ↓reduceIte, h1, h4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
          · have hsh := hmod_shift c' c
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one,
              Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, Nat.cast_zero, Nat.cast_one, add_zero,
              ↓reduceIte, false_and, and_false, true_and, and_true, false_or, or_false]
            have hsh' : ((c'.val : ZMod d) = (c.val : ZMod d) - 1) ↔
                ((c.val : ZMod d) = (c'.val : ZMod d) + 1) := by
              constructor <;> intro h <;> linear_combination -h
            simp only [hsh']
            by_cases hc0 : c.val = 1 ∧ c'.val = 0
            · have hms : (c.val : ZMod d) = (c'.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, by omega⟩)
              simp only [hms, ↓reduceIte]
              simp only [hc0.1, hc0.2, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
                show (1 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 0) by omega,
                false_and, and_false, true_and, and_true, or_false, false_or, or_true, true_or,
                zero_mul, mul_zero, add_zero, zero_add, sub_zero,
                Complex.star_def, Complex.conj_ofReal, star_neg, star_one, mul_one, one_mul, mul_neg]
              dsimp only [w0]; push_cast; ring
            · by_cases hc1 : c.val = 2 ∧ c'.val = 1
              · have hms : (c.val : ZMod d) = (c'.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, by omega⟩)
                simp only [hms, ↓reduceIte]
                simp [hc1.1, hc1.2, show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ 0 by omega,
                  show ¬ (2 ≤ 1) by omega]
              · by_cases hcd : c.val = 0 ∧ c'.val = d - 1
                · have hms : (c.val : ZMod d) = (c'.val : ZMod d) + 1 := hsh.mpr (Or.inr ⟨hcd.2, hcd.1⟩)
                  simp only [hms, ↓reduceIte]
                  simp [hcd.1, hcd.2, show d - 1 ≠ 0 by omega, show d - 1 ≠ 1 by omega,
                    show ¬ (d - 1 ≤ d - 2) by omega]
                · by_cases hch : 2 ≤ c'.val ∧ c'.val ≤ d - 2 ∧ c.val = c'.val + 1
                  · have hms : (c.val : ZMod d) = (c'.val : ZMod d) + 1 := hsh.mpr (Or.inl ⟨by omega, hch.2.2⟩)
                    simp only [hms, hch.1, hch.2.1, hch.2.2, ↓reduceIte, show c'.val ≠ 0 by omega,
                      show c'.val ≠ 1 by omega, show c'.val ≠ d - 1 by omega, show c.val ≠ 0 by omega,
                      show c.val ≠ 1 by omega, false_and, and_false, and_true, true_and,
                      zero_mul, mul_zero, add_zero, zero_add, sub_zero]
                    push_cast; simp
                  · have hnms : (c.val : ZMod d) ≠ (c'.val : ZMod d) + 1 := by
                      intro hm
                      rcases hsh.mp hm with ⟨hlt, heq⟩ | ⟨h1, h2⟩
                      · by_cases hc_val0 : c'.val = 0
                        · exact hc0 ⟨by omega, hc_val0⟩
                        · by_cases hc_val1 : c'.val = 1
                          · exact hc1 ⟨by omega, hc_val1⟩
                          · exact hch ⟨by omega, by omega, heq⟩
                      · exact hcd ⟨h2, h1⟩
                    simp only [hnms, ↓reduceIte, false_and, and_false, zero_mul, mul_zero,
                      add_zero, zero_add, sub_zero]
                    have h1 : (if c.val = 1 then (1 : ℂ) else 0) * star (if c'.val = 0 then (-1 : ℂ) else 0) = 0 := by
                      by_cases h : c.val = 1
                      · simp [h, show c'.val ≠ 0 from fun h' => hc0 ⟨h, h'⟩]
                      · simp [h]
                    have h4 : (if 2 ≤ c'.val ∧ c'.val ≤ d - 2 ∧ c.val = c'.val + 1 then (α : ℂ) else 0) = 0 :=
                      if_neg hch
                    simp only [hc0, hc1, hcd, ↓reduceIte, h1, h4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
          · exact absurd rfl hjk
    rw [hdiag]
    apply diagonal_nonneg_posSemidef
    rintro ⟨j, c⟩
    have hRch_diag : ∀ j c, Rch (j, c) (j, c) =
        if j = 1 ∧ 2 ≤ c.val ∧ c.val ≤ d - 2 then ((x c.val : ℝ) : ℂ)
        else if j = 0 ∧ 3 ≤ c.val ∧ c.val ≤ d - 1 then (((α ^ 2 / x (c.val - 1) : ℝ)) : ℂ)
        else 0 := by
      intro j c
      have h := hRch_entry j j c c
      simp only [partialTransposeA, Matrix.of_apply, ↓reduceIte] at h
      exact h
    simp only [D2, Matrix.sub_apply, Matrix.add_apply, QF_s, WF_s, R2_s,
      partialTransposeA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ketbra, vecOuter,
      vR2tgt, hRch_diag, q_scaled]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
        false_and, and_false, true_and, and_true, or_false]
      by_cases hc0 : c.val = 0
      · simp [hc0, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, show ¬ (3 ≤ 0) by omega]
      · by_cases hc1 : c.val = 1
        · simp [hc1, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega, show ¬ (3 ≤ 1) by omega]; linarith
        · by_cases hc2 : c.val = 2
          · simp [hc2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show ¬ (3 ≤ 2) by omega]
          · have hc3 : 3 ≤ c.val ∧ c.val ≤ d - 1 := ⟨by omega, by omega⟩
            simp only [Fin.zero_eta, Fin.isValue, hc0, hc1, hc2, hc3, ↓reduceIte, false_and,
              and_false, and_self, or_false, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
              Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.zero_re]
            have hch := hx_chain (c.val - 1) (by omega) (by omega)
            have hx_p : 0 < x (c.val - 1) := hx_pos (c.val - 1) (by omega) (by omega)
            have hc1' : c.val - 1 + 1 = c.val := by omega
            rw [hc1'] at hch
            have hdiv : α ^ 2 / x (c.val - 1) ≤ 1 - x c.val := (div_le_iff₀ hx_p).mpr (by linarith)
            linarith
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ↓reduceIte,
        false_and, and_false, true_and, and_true, or_false]
      by_cases hc0 : c.val = 0
      · simp [hc0, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 0) by omega]; linarith
      · by_cases hc1 : c.val = 1
        · simp [hc1, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ d - 1 by omega, show ¬ (2 ≤ 1) by omega]
        · by_cases hcd : c.val = d - 1
          · simp only [Fin.mk_one, Fin.isValue, hcd, ↓reduceIte, show d - 1 ≠ 0 by omega,
              show d - 1 ≠ 1 by omega, show ¬ (d - 1 ≤ d - 2) by omega, false_and, and_false,
              or_false, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
              Complex.sub_re, Complex.add_re, Complex.ofReal_re]
            have hsym := hx_sym 2 le_rfl (by omega)
            have hsub : d + 1 - 2 = d - 1 := by omega
            rw [hsub] at hsym; linarith
          · have hc2 : 2 ≤ c.val ∧ c.val ≤ d - 2 := ⟨by omega, by omega⟩
            simp only [Fin.mk_one, Fin.isValue, hc0, hc1, hcd, hc2, ↓reduceIte, false_and,
              and_false, and_self, or_false, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
              Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.zero_re]
            linarith
  obtain ⟨D2, hD2_psd, hD2_def⟩ := hD2_exists
  refine ⟨P1_core + D1, R1_s, D2, R2_s, ?_, ?_, hD2_psd, ?_, ?_, ?_⟩
  · exact ((ketbra_posSemidef vP1).smul (by
      have : 0 ≤ α + w0 := by linarith [hw0']
      exact_mod_cast this)).add hD1_psd
  · exact (((ketbra_posSemidef vR1sp1).add (ketbra_posSemidef vR1sp2)).smul (by
      have : 0 ≤ (2 * (1 - x 2))⁻¹ := inv_nonneg.mpr (by linarith)
      exact_mod_cast this)).add hRch_psd
  · exact ((ketbra_posSemidef vR2tgt).smul (by
      have : 0 ≤ 2 * b0 := by linarith [hb0']
      exact_mod_cast this)).add hRch_psd
  · rw [hD1_def]; abel
  · rw [hD2_def]; abel

/-- Evaluation of `Re Tr(W J_{CZ_d}) = 3 + α - α² / (1 - x₂)` in the Fourier basis. -/
private lemma czd_chain_eval (d' : ℕ) (hd : 4 ≤ d' + 1)
    (α : ℝ) (x : ℕ → ℝ)
    (FGd : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℂ)
    (WF_s : Matrix (Fin 2 × Fin (d' + 1)) (Fin 2 × Fin (d' + 1)) ℂ)
    (hFGd : ∀ y c, FGd y c = (((Real.sqrt ((d' + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * omegaD (d' + 1) ^ (c.val * y.val))
    (hWF00_s : WF_s (0, ⟨0, by omega⟩) (0, ⟨0, by omega⟩) = ((1 - (1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2)) : ℝ) : ℂ))
    (hWF11_s : WF_s (1, ⟨1, by omega⟩) (1, ⟨1, by omega⟩) = ((1 - (1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2)) : ℝ) : ℂ))
    (hWF01_s : WF_s (0, ⟨0, by omega⟩) (1, ⟨1, by omega⟩) = ((α + 2 * ((1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2))) : ℝ) : ℂ))
    (hWF10_s : WF_s (1, ⟨1, by omega⟩) (0, ⟨0, by omega⟩) = ((α + 2 * ((1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2))) : ℝ) : ℂ)) :
    let d : ℕ := d' + 1
    let UF := kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FGd
    let s : ℂ := ((d : ℝ)⁻¹ : ℂ)
    let W := UF * (s • WF_s) * UFᴴ
    (W * ketbra (fun p : Fin 2 × Fin d =>
      if p.1 = 0 then 1 else Complex.exp (2 * Real.pi * Complex.I * (p.2.val : ℂ) / (d : ℂ)))).trace.re =
      3 + α - α ^ 2 / (1 - x 2) := by
  intro d UF s W
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let b0 : ℝ := (1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2))
  let a0 : ℝ := 1 - b0
  let w0 : ℝ := α + 2 * b0
  let WF := s • WF_s
  let uVec : Fin 2 × Fin d → ℂ := fun p => if p.1 = 0 then 1 else omegaD d ^ p.2.val
  have hu_eq : (fun p : Fin 2 × Fin d =>
      if p.1 = 0 then 1 else Complex.exp (2 * Real.pi * Complex.I * (p.2.val : ℂ) / (d : ℂ))) = uVec := by
    ext ⟨a, b⟩
    fin_cases a <;> simp [uVec, omegaD, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [hu_eq, trace_mul_ketbra]
  have hUFu : UFᴴ.mulVec uVec = fun ⟨j, c⟩ =>
      if (j = 0 ∧ c.val = 0) ∨ (j = 1 ∧ c.val = 1) then (Real.sqrt (d : ℝ) : ℂ) else 0 := by
    ext ⟨j, c⟩
    simp only [Matrix.mulVec, dotProduct, UF, kron_conjTranspose, Matrix.conjTranspose_one,
      kron, Matrix.of_apply, Matrix.one_apply, Matrix.conjTranspose_apply, hFGd, uVec,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hpull : ∀ f : Fin d → ℂ,
          (∑ b : Fin d, ((starRingEnd ℂ) (omegaD d ^ (c.val * b.val)) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) * f b) =
          (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * ∑ b : Fin d, star (omegaD d ^ (c.val * b.val)) * f b := by
        intro f; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by
          simp only [Complex.star_def]; ring
      rw [hpull]
      have hsqd' : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (d : ℂ) = (Real.sqrt (d : ℝ) : ℂ) := by
        have hd_eq : (d : ℂ) = (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hd_pos)]; simp
        have hinv : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hd_pos))]; simp
        rw [hd_eq, ← mul_assoc, hinv, one_mul]
      have hgeom_fin : ∀ (k : ℕ), k < d →
          (∑ b : Fin d, omegaD d ^ (k * b.val)) = if k = 0 then (d : ℂ) else 0 := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0; simp [d]
        · simp only [hk0, ↓reduceIte]
          have hr_ne : omegaD d ^ k ≠ 1 := by
            intro h1
            have hval : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) = 1 := by
              have heq : omegaD d ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) := by
                simp only [omegaD, ← Complex.exp_nat_mul]; congr 1; ring
              rwa [← heq]
            rw [Complex.exp_eq_one_iff] at hval
            obtain ⟨m, hm⟩ := hval
            have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
              mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
            have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
            have hm_eq : (k : ℂ) = (m : ℂ) * (d : ℂ) := by
              have h2 : (2 * Real.pi * Complex.I * (k : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := by
                calc 2 * Real.pi * Complex.I * (k : ℂ)
                    = (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) * (d : ℂ) := by field_simp [hd_ne]
                  _ = (m : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := by rw [hm]
              exact mul_left_cancel₀ h2piI (by linear_combination h2)
            have hm_re : (k : ℝ) = (m : ℝ) * (d : ℝ) := by exact_mod_cast congr_arg Complex.re hm_eq
            have hm_int : (k : ℤ) = m * (d : ℤ) := by exact_mod_cast hm_re
            have hkd : (k : ℤ) < (d : ℤ) := by omega
            have hkpos : (0 : ℤ) < (k : ℤ) := by omega
            have hdpos : (0 : ℤ) < (d : ℤ) := by omega
            have h0 : 0 < m := by nlinarith
            have h1' : 1 ≤ m := by omega
            nlinarith
          have hpow : (omegaD d ^ k) ^ d = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, omegaD_pow_d (by omega), one_pow]
          have hsum_eq : (∑ b : Fin d, omegaD d ^ (k * b.val)) = ∑ b ∈ Finset.range d, (omegaD d ^ k) ^ b := by
            rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun b _ => by rw [pow_mul]
          rw [hsum_eq, geom_sum_eq hr_ne, hpow, sub_self, zero_div]
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, false_and, or_false, true_and]
        have hsum_star : (∑ b : Fin d, star (omegaD d ^ (c.val * b.val))) =
            star (∑ b : Fin d, omegaD d ^ (c.val * b.val)) := (map_sum (starRingEnd ℂ) _ _).symm
        rw [hsum_star, hgeom_fin c.val c.isLt]
        by_cases hc0 : c.val = 0
        · simp only [hc0, ↓reduceIte, Complex.star_def, Complex.conj_natCast, hsqd', true_or]
        · simp [hc0]
      · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
          false_and, false_or, true_and]
        have hsum_shift : (∑ b : Fin d, star (omegaD d ^ (c.val * b.val)) * omegaD d ^ b.val) =
            if c.val = 1 then (d : ℂ) else 0 := by
          by_cases hc1 : c.val = 1
          · simp only [hc1, ↓reduceIte, one_mul]
            have h1 : ∀ b : Fin d, star (omegaD d ^ b.val) * omegaD d ^ b.val = 1 := fun b => by
              rw [star_pow, ← mul_pow, omegaD_star_mul_self, one_pow]
            simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          · simp only [hc1, ↓reduceIte]
            by_cases hc0 : c.val = 0
            · have hrew : (∑ b : Fin d, star (omegaD d ^ (c.val * b.val)) * omegaD d ^ b.val) =
                  ∑ b : Fin d, omegaD d ^ (1 * b.val) :=
                Finset.sum_congr rfl fun b _ => by simp [hc0]
              rw [hrew, hgeom_fin 1 (by omega)]; simp
            · have hrew : (∑ b : Fin d, star (omegaD d ^ (c.val * b.val)) * omegaD d ^ b.val) =
                  star (∑ b : Fin d, omegaD d ^ ((c.val - 1) * b.val)) := by
                rw [Complex.star_def, map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                have hsplit : c.val * b.val = (c.val - 1) * b.val + b.val := by
                  have : 1 ≤ c.val := by omega
                  calc c.val * b.val = (c.val - 1 + 1) * b.val := by rw [Nat.sub_add_cancel this]
                    _ = (c.val - 1) * b.val + b.val := by ring
                rw [hsplit, pow_add, map_mul, mul_assoc, ← Complex.star_def,
                  star_pow, star_pow, ← mul_pow, omegaD_star_mul_self, one_pow, mul_one]
              rw [hrew, hgeom_fin (c.val - 1) (by omega)]
              have hne : c.val - 1 ≠ 0 := by omega
              simp [hne]
        rw [hsum_shift]
        by_cases hc1 : c.val = 1
        · simp only [hc1, ↓reduceIte, hsqd']
        · simp [hc1]
    · intro j' _ hj'; refine Finset.sum_eq_zero fun b _ => by simp [hj', Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  have hquad : star uVec ⬝ᵥ W.mulVec uVec = star (UFᴴ.mulVec uVec) ⬝ᵥ WF.mulVec (UFᴴ.mulVec uVec) := by
    dsimp only [W, WF]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hquad, hUFu]
  let p0 : Fin 2 × Fin d := (0, ⟨0, by omega⟩)
  let p1 : Fin 2 × Fin d := (1, ⟨1, by omega⟩)
  have hp01 : p0 ≠ p1 := by simp [p0, p1]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  have hsum2 : ∀ f : Fin 2 × Fin d → ℂ,
      (∑ p : Fin 2 × Fin d,
        star (if (p.1 = 0 ∧ p.2.val = 0) ∨ (p.1 = 1 ∧ p.2.val = 1) then (Real.sqrt (d : ℝ) : ℂ) else 0) * f p) =
      (Real.sqrt (d : ℝ) : ℂ) * (f p0 + f p1) := by
    intro f
    rw [Finset.sum_eq_add p0 p1 hp01]
    · simp only [p0, p1, true_and, true_or, or_true, ↓reduceIte, Complex.star_def,
        Complex.conj_ofReal]; ring
    · intro p _ hp
      have hnot : ¬ ((p.1 = 0 ∧ p.2.val = 0) ∨ (p.1 = 1 ∧ p.2.val = 1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hp.1 (Prod.ext h1 (Fin.ext h2))
        · exact hp.2 (Prod.ext h1 (Fin.ext h2))
      simp only [hnot, ↓reduceIte, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ p0) h
    · intro h; exact absurd (Finset.mem_univ p1) h
  have hsum2' : ∀ q : Fin 2 × Fin d,
      (∑ p : Fin 2 × Fin d, WF q p *
        (if (p.1 = 0 ∧ p.2.val = 0) ∨ (p.1 = 1 ∧ p.2.val = 1) then (Real.sqrt (d : ℝ) : ℂ) else 0)) =
      (Real.sqrt (d : ℝ) : ℂ) * (WF q p0 + WF q p1) := by
    intro q
    rw [Finset.sum_eq_add p0 p1 hp01]
    · simp only [p0, p1, true_and, true_or, or_true, ↓reduceIte]; ring
    · intro p _ hp
      have hnot : ¬ ((p.1 = 0 ∧ p.2.val = 0) ∨ (p.1 = 1 ∧ p.2.val = 1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hp.1 (Prod.ext h1 (Fin.ext h2))
        · exact hp.2 (Prod.ext h1 (Fin.ext h2))
      simp only [hnot, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ p0) h
    · intro h; exact absurd (Finset.mem_univ p1) h
  rw [hsum2, hsum2' p0, hsum2' p1]
  have hWF00 : WF p0 p0 = s * (a0 : ℂ) := by
    simp only [WF, Matrix.smul_apply, smul_eq_mul, p0, hWF00_s, a0, b0]
  have hWF11 : WF p1 p1 = s * (a0 : ℂ) := by
    simp only [WF, Matrix.smul_apply, smul_eq_mul, p1, hWF11_s, a0, b0]
  have hWF01 : WF p0 p1 = s * (w0 : ℂ) := by
    simp only [WF, Matrix.smul_apply, smul_eq_mul, p0, p1, hWF01_s, w0, b0]
  have hWF10 : WF p1 p0 = s * (w0 : ℂ) := by
    simp only [WF, Matrix.smul_apply, smul_eq_mul, p0, p1, hWF10_s, w0, b0]
  rw [hWF00, hWF11, hWF01, hWF10]
  have hsqd : (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) * s = 1 := by
    dsimp only [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hd_pos)]
    push_cast; exact mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hd_pos)
  have hval : (Real.sqrt (d : ℝ) : ℂ) *
      ((Real.sqrt (d : ℝ) : ℂ) * (s * (a0 : ℂ) + s * (w0 : ℂ)) +
       (Real.sqrt (d : ℝ) : ℂ) * (s * (w0 : ℂ) + s * (a0 : ℂ))) =
      ((2 * (a0 + w0) : ℝ) : ℂ) := by
    push_cast
    linear_combination (2 * (a0 : ℂ) + 2 * (w0 : ℂ)) * hsqd
  rw [hval, Complex.ofReal_re]
  dsimp only [a0, w0, b0]
  ring

/-- **General M\"obius–Chebyshev chain lower bound for `CZ_d` (`d ≥ 4`):**
    Given `α ∈ (0, 1/2]` and `x : Fin d → ℝ` satisfying the symmetric chain inequalities
    `x_k ∈ (0, 1)` (`2 ≤ k ≤ d - 1`), `x_k (1 - x_{k+1}) ≥ α²` (`2 ≤ k ≤ d - 2`),
    `x_{d + 1 - k} = 1 - x_k` (`2 ≤ k ≤ d - 1`), and `0 < b₀ := (1/2)(1 - α - α²/(1 - x₂))`,
    we have `3 + α - α² / (1 - x₂) ≤ γ_LO(CZ_d)`. -/
theorem czd_chain_lower_bound
    {d : ℕ} (hd : 4 ≤ d)
    (α : ℝ) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    (x : ℕ → ℝ)
    (hx_pos : ∀ k, 2 ≤ k → k ≤ d - 1 → 0 < x k)
    (hx_lt1 : ∀ k, 2 ≤ k → k ≤ d - 1 → x k < 1)
    (hx_chain : ∀ k, 2 ≤ k → k ≤ d - 2 → α ^ 2 ≤ x k * (1 - x (k + 1)))
    (hx_sym : ∀ k, 2 ≤ k → k ≤ d - 1 → x (d + 1 - k) = 1 - x k)
    (hb0_pos : 0 < (1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2))) :
    3 + α - α ^ 2 / (1 - x 2) ≤ gammaLO (czGate d) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let d : ℕ := d' + 1
  haveI : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hx2_lt1 : x 2 < 1 := hx_lt1 2 le_rfl (by omega)
  have h1mx2_pos : 0 < 1 - x 2 := sub_pos.mpr hx2_lt1
  let b0 : ℝ := (1 / 2 : ℝ) * (1 - α - α ^ 2 / (1 - x 2))
  have hb0' : 0 < b0 := hb0_pos
  let a0 : ℝ := 1 - b0
  let w0 : ℝ := α + 2 * b0
  have ha0_pos : 0 < a0 := by
    have hb0_lt : b0 < 1 / 2 := by
      dsimp only [b0]
      have hfrac : 0 < α ^ 2 / (1 - x 2) := div_pos (sq_pos_of_pos hα_pos) h1mx2_pos
      linarith
    dsimp only [a0]; linarith
  let q_scaled : Fin 2 → Fin d → ℝ := fun j k =>
    if j = 0 then (if k.val = 0 then a0 else if k.val = 1 then b0 else 1 - x k.val)
    else (if k.val = 0 then b0 else if k.val = 1 then a0 else x k.val)
  let q : Fin 2 → Fin d → ℝ := fun j k => (d : ℝ)⁻¹ * q_scaled j k
  let QF_s : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := czdQF_s d' α x
  let WF_s : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := czdWF_s d' α x
  obtain ⟨P1_s, R1_s, P2_s, R2_s, hP1_s, hR1_s, hP2_s, hR2_s, hplus_s, hminus_s⟩ :=
    czd_chain_witness_decomp d' hd α hα_pos hα_le x hx_pos hx_lt1 hx_chain hx_sym hb0_pos
  -- Scale by (1/d) and conjugate by U_F = I_2 ⊗ FG_d to apply Lemma 1(a) and 1(b)
  let FGd : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun x c =>
    (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * omegaD d ^ (c.val * x.val)
  let UF : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := kron (1 : Matrix (Fin 2) (Fin 2) ℂ) FGd
  let s : ℂ := ((d : ℝ)⁻¹ : ℂ)
  let WF : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := s • WF_s
  let QF : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := s • QF_s
  let P1F : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := s • P1_s
  let R1F : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := s • R1_s
  let P2F : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := s • P2_s
  let R2F : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := s • R2_s
  have hs_nn : (0 : ℂ) ≤ s := by
    rw [show s = (((d : ℝ)⁻¹ : ℝ) : ℂ) by simp [s]]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hd_pos))
  have hP1F_psd : P1F.PosSemidef := hP1_s.smul hs_nn
  have hR1F_psd : R1F.PosSemidef := hR1_s.smul hs_nn
  have hP2F_psd : P2F.PosSemidef := hP2_s.smul hs_nn
  have hR2F_psd : R2F.PosSemidef := hR2_s.smul hs_nn
  have hplusF : QF + WF = P1F + partialTransposeA R1F := by
    have hpt : partialTransposeA (s • R1_s) = s • partialTransposeA R1_s := by
      ext ⟨a, b⟩ ⟨a', b'⟩; simp [partialTransposeA]
    dsimp only [QF, WF, P1F, R1F]
    rw [hpt, ← smul_add, ← smul_add, hplus_s]
  have hminusF : QF - WF = P2F + partialTransposeA R2F := by
    have hpt : partialTransposeA (s • R2_s) = s • partialTransposeA R2_s := by
      ext ⟨a, b⟩ ⟨a', b'⟩; simp [partialTransposeA]
    dsimp only [QF, WF, P2F, R2F]
    rw [hpt, ← smul_sub, ← smul_add, hminus_s]
  let W : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := UF * WF * UFᴴ
  let Q : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := UF * QF * UFᴴ
  let P1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := UF * P1F * UFᴴ
  let R1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := UF * R1F * UFᴴ
  let P2 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := UF * P2F * UFᴴ
  let R2 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := UF * R2F * UFᴴ
  have hplus : Q + W = P1 + partialTransposeA R1 := by
    dsimp only [Q, W, P1, R1, UF]
    rw [kron_conjTranspose, Matrix.conjTranspose_one, partialTransposeA_conj_kron_one]
    calc kron 1 FGd * QF * kron 1 FGdᴴ + kron 1 FGd * WF * kron 1 FGdᴴ
        = kron 1 FGd * (QF + WF) * kron 1 FGdᴴ := by rw [Matrix.mul_add, Matrix.add_mul]
      _ = kron 1 FGd * (P1F + partialTransposeA R1F) * kron 1 FGdᴴ := by rw [hplusF]
      _ = kron 1 FGd * P1F * kron 1 FGdᴴ + kron 1 FGd * partialTransposeA R1F * kron 1 FGdᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
  have hminus : Q - W = P2 + partialTransposeA R2 := by
    dsimp only [Q, W, P2, R2, UF]
    rw [kron_conjTranspose, Matrix.conjTranspose_one, partialTransposeA_conj_kron_one]
    calc kron 1 FGd * QF * kron 1 FGdᴴ - kron 1 FGd * WF * kron 1 FGdᴴ
        = kron 1 FGd * (QF - WF) * kron 1 FGdᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = kron 1 FGd * (P2F + partialTransposeA R2F) * kron 1 FGdᴴ := by rw [hminusF]
      _ = kron 1 FGd * P2F * kron 1 FGdᴴ + kron 1 FGd * partialTransposeA R2F * kron 1 FGdᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
  -- Check Q satisfies sub-unital bound via Lemma 1(b) on G = ZMod (d' + 1)
  have hQ_sub : ∀ (CA : Matrix (Fin 2) (Fin 2) ℂ) (CB : Matrix (Fin d) (Fin d) ℂ),
      CA.PosSemidef → (∀ a, (CA a a).re ≤ 1) →
      CB.PosSemidef → (∀ b, (CB b b).re ≤ 1) →
      (Q * kron CA CB).trace.re ≤ 1 := by
    intro CA CB hCA_psd hCA_sub hCB_psd hCB_sub
    have hsub := czd_Q_subunital_bound d' hd q ((d : ℝ)⁻¹ * α)
      (by
        intro j c
        have hc_lt : c.val < d' + 1 := c.isLt
        apply mul_nonneg (inv_nonneg.mpr (le_of_lt hd_pos))
        fin_cases j
        · simp only [q_scaled, Fin.zero_eta, Fin.isValue, ↓reduceIte]
          split_ifs with h0 h1
          · exact le_of_lt ha0_pos
          · exact le_of_lt hb0'
          · exact sub_nonneg.mpr (le_of_lt (hx_lt1 c.val (by omega) (by omega)))
        · simp only [q_scaled, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          split_ifs with h0 h1
          · exact le_of_lt hb0'
          · exact le_of_lt ha0_pos
          · exact le_of_lt (hx_pos c.val (by omega) (by omega)))
      (by
        intro c
        simp only [q, q_scaled, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> try dsimp only [a0]
        · exact le_of_eq (by ring)
        · exact le_of_eq (by ring)
        · exact le_of_eq (by ring))
      (mul_nonneg (inv_nonneg.mpr (le_of_lt hd_pos)) (le_of_lt hα_pos))
      (by
        have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        have h1 : (2 * (d : ℝ))⁻¹ = (d : ℝ)⁻¹ * (1 / 2 : ℝ) := by field_simp [hdne]
        change (d : ℝ)⁻¹ * α ≤ (2 * (d : ℝ))⁻¹
        rw [h1]
        exact mul_le_mul_of_nonneg_left hα_le (inv_nonneg.mpr (le_of_lt hd_pos)))
      CA CB hCA_psd hCA_sub hCB_psd hCB_sub FGd QF
      (fun x c => rfl)
      (fun j k c c' => by
        simp only [QF, QF_s, czdQF_s, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, s, q,
          q_scaled, a0, b0]
        split_ifs <;> simp [Complex.ofReal_mul])
    dsimp only [Q, UF]
    exact hsub
  -- Existence of a finite LO decomposition of czGate d
  have hne : ∃ (k : ℕ) (a : Fin k → ℝ)
      (M : Fin k → Matrix ((Fin 2 × Fin 2) × (Fin d × Fin d)) ((Fin 2 × Fin 2) × (Fin d × Fin d)) ℂ),
      (∀ i, IsSignedLO (M i)) ∧ choiMat (czGate d) = ∑ i, (a i : ℂ) • M i := by
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j =>
      Matrix.diagonal fun a => if a = j then 1 else 0
    let V : Fin 2 → Matrix (Fin d) (Fin d) ℂ := fun j =>
      Matrix.diagonal fun b => if j = 0 then 1 else omegaD d ^ b.val
    have hcz : czGate d = controlledUnitary P V := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [czGate, diagUnitary, controlledUnitary, Matrix.diagonal_apply, Matrix.sum_apply,
        Fin.sum_univ_two, kron, Matrix.of_apply, P, V]
      fin_cases a <;> fin_cases a' <;> by_cases hbb : b = b' <;>
        simp [hbb, omegaD, ← Complex.exp_nat_mul, Fin.reduceEq] <;> congr 1 <;> ring
    rw [hcz]
    exact exists_lo_decomp_of_controlled P V
      ⟨fun j => by ext a a'; fin_cases j <;> fin_cases a <;> fin_cases a' <;> simp [P],
       fun j k => by
         ext a a'; fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases a' <;>
           simp [P, Matrix.mul_apply, Fin.sum_univ_two],
       by ext a a'; fin_cases a <;> fin_cases a' <;> simp [P, Fin.sum_univ_two]⟩
      (fun j => by
        ext b b'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single b]
        · by_cases hbb : b = b'
          · subst hbb
            fin_cases j
            · simp
            · dsimp only
              simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, star_pow, ← mul_pow]
              rw [omegaD_star_mul_self, one_pow, Matrix.one_apply_eq]
          · simp [hbb]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ b) h)
  -- Apply Lemma 1(a) and evaluate Tr(W J_{CZ_d}) = 2(a0 + w0) = 3 + α - α²/(1 - x₂)
  let uCZ : Fin 2 → Fin d → ℂ := fun a b =>
    if a = 0 then 1 else Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / (d : ℂ))
  have hcz_def : czGate d = diagUnitary uCZ := rfl
  rw [hcz_def] at hne ⊢
  have hlb := lem_wq_gammaLO_ge uCZ
    W Q P1 R1 P2 R2
    (hP1F_psd.mul_mul_conjTranspose_same UF)
    (hR1F_psd.mul_mul_conjTranspose_same UF)
    (hP2F_psd.mul_mul_conjTranspose_same UF)
    (hR2F_psd.mul_mul_conjTranspose_same UF)
    hplus hminus hQ_sub hne
  have heval : (W * ketbra (fun p : Fin 2 × Fin d => uCZ p.1 p.2)).trace.re =
      3 + α - α ^ 2 / (1 - x 2) :=
    czd_chain_eval d' hd α x FGd WF_s (fun _ _ => rfl)
      (by simp [WF_s, czdWF_s]) (by simp [WF_s, czdWF_s])
      (by simp [WF_s, czdWF_s]) (by simp [WF_s, czdWF_s])
  exact heval ▸ hlb

/-- **Theorem 4(a) (Uniform `ℚ(√2)` lower bound):** For every `d ≥ 4`,
    `γ_LO(CZ_d) ≥ 6 - 2√2 ≥ 3.171572`. -/
theorem thm_czd_uniform_sqrt2 {d : ℕ} (hd : 4 ≤ d) :
    (3.171572 : ℝ) ≤ 6 - 2 * Real.sqrt 2 ∧ 6 - 2 * Real.sqrt 2 ≤ gammaLO (czGate d) := by
  have hsqrt2_lt : Real.sqrt 2 < 1.414214 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_gt : (1.414213 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨by linarith, ?_⟩
  let α : ℝ := 1 - Real.sqrt 2 / 2
  let x : ℕ → ℝ := fun k => if k = 2 then α else if k = d - 1 then 1 - α else 1 / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 / 2 := by dsimp only [α]; linarith
  have hlb := czd_chain_lower_bound hd α hα_pos (le_of_lt hα_lt) x
    (by intro k hk1 hk2; dsimp only [x]; split_ifs <;> linarith)
    (by intro k hk1 hk2; dsimp only [x]; split_ifs <;> linarith)
    (by
      intro k hk1 hk2
      dsimp only [x]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      by_cases hk_2 : k = 2
      · subst hk_2
        by_cases hd4 : d = 4
        · subst hd4; simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by omega]; nlinarith
        · simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ d - 1 by omega]; nlinarith
      · by_cases hk_d2 : k = d - 2
        · have hk1' : k + 1 = d - 1 := by omega
          simp only [hk_2, hk1', ↓reduceIte, show k ≠ d - 1 by omega, show d - 1 ≠ 2 by omega]; nlinarith
        · simp only [hk_2, ↓reduceIte, show k ≠ d - 1 by omega, show k + 1 ≠ 2 by omega,
            show k + 1 ≠ d - 1 by omega]; nlinarith)
    (by
      intro k hk1 hk2
      dsimp only [x]
      by_cases hk_2 : k = 2
      · subst hk_2
        simp only [↓reduceIte, show d + 1 - 2 = d - 1 by omega, show d - 1 ≠ 2 by omega]
      · by_cases hk_d1 : k = d - 1
        · subst hk_d1
          simp only [↓reduceIte, show d + 1 - (d - 1) = 2 by omega, show d - 1 ≠ 2 by omega]
          ring
        · simp only [hk_2, hk_d1, ↓reduceIte, show d + 1 - k ≠ 2 by omega,
            show d + 1 - k ≠ d - 1 by omega]
          norm_num)
    (by
      dsimp only [x, α]; simp only [↓reduceIte]
      have h1 : 1 - (1 - Real.sqrt 2 / 2) = Real.sqrt 2 / 2 := by ring
      rw [h1]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hne : Real.sqrt 2 / 2 ≠ 0 := by linarith
      have hcalc : (1 / 2 : ℝ) * (Real.sqrt 2 / 2 - (1 - Real.sqrt 2 / 2) ^ 2 / (Real.sqrt 2 / 2)) =
          1 - Real.sqrt 2 / 2 := by
        field_simp [hne]; nlinarith [hsq2]
      rw [hcalc]; linarith)
  have heq : 3 + α - α ^ 2 / (1 - x 2) = 6 - 2 * Real.sqrt 2 := by
    dsimp only [x, α]; simp only [↓reduceIte]
    have h1 : 1 - (1 - Real.sqrt 2 / 2) = Real.sqrt 2 / 2 := by ring
    rw [h1]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hne : Real.sqrt 2 / 2 ≠ 0 := by linarith
    field_simp [hne]; nlinarith
  rwa [heq] at hlb

/-- **Theorem 4(b) (Uniform exact rational bound):** For every `d ≥ 6`,
    `γ_LO(CZ_d) ≥ 16 / 5`. -/
theorem thm_czd_uniform_16_5 {d : ℕ} (hd : 6 ≤ d) :
    (16 / 5 : ℝ) ≤ gammaLO (czGate d) := by
  let x : ℕ → ℝ := fun k =>
    if k = 2 then 1 / 6
    else if k = 3 then 1 / 3
    else if k = d - 2 then 2 / 3
    else if k = d - 1 then 5 / 6
    else 1 / 2
  have hlb := czd_chain_lower_bound (by omega : 4 ≤ d) (1 / 3) (by norm_num) (by norm_num) x
    (by intro k _ _; dsimp only [x]; split_ifs <;> norm_num)
    (by intro k _ _; dsimp only [x]; split_ifs <;> norm_num)
    (by
      intro k hk1 hk2
      dsimp only [x]
      split_ifs <;> norm_num <;> omega)
    (by
      intro k hk1 hk2
      dsimp only [x]
      by_cases h2 : k = 2
      · subst h2; simp [show d + 1 - 2 = d - 1 by omega, show d - 1 ≠ 2 by omega,
          show d - 1 ≠ 3 by omega, show d - 1 ≠ d - 2 by omega]; norm_num
      · by_cases h3 : k = 3
        · subst h3; simp [show d + 1 - 3 = d - 2 by omega, show d - 2 ≠ 2 by omega,
            show d - 2 ≠ 3 by omega]; norm_num
        · by_cases hd2 : k = d - 2
          · subst hd2; simp [show d + 1 - (d - 2) = 3 by omega, show d - 2 ≠ 2 by omega,
              show d - 2 ≠ 3 by omega]; norm_num
          · by_cases hd1 : k = d - 1
            · subst hd1; simp [show d + 1 - (d - 1) = 2 by omega, show d - 1 ≠ 2 by omega,
                show d - 1 ≠ 3 by omega, show d - 1 ≠ d - 2 by omega]; norm_num
            · simp [h2, h3, hd2, hd1, show d + 1 - k ≠ 2 by omega, show d + 1 - k ≠ 3 by omega,
                show d + 1 - k ≠ d - 2 by omega, show d + 1 - k ≠ d - 1 by omega]; norm_num)
    (by dsimp only [x]; norm_num)
  have heq : 3 + (1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 2 / (1 - x 2) = 16 / 5 := by
    dsimp only [x]; norm_num
  rwa [heq] at hlb

/-- **Theorem 4(c) (Closed-form Chebyshev continued-fraction bound):** For every `d ≥ 4`,
    `γ_LO(CZ_d) ≥ (5 + √2)/2 - (√2/2) / ((√2 + 1)^(d - 1) + 1)`, converging to
    `(5 + √2)/2 ≥ 3.207106` as `d → ∞`. -/
theorem thm_czd_chebyshev {d : ℕ} (hd : 4 ≤ d) :
    (5 + Real.sqrt 2) / 2 - (Real.sqrt 2 / 2) / ((Real.sqrt 2 + 1) ^ (d - 1) + 1) ≤
      gammaLO (czGate d) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  let α : ℝ := Real.sqrt 2 / 4
  let xs : ℝ := (2 - Real.sqrt 2) / 4
  let μ : ℝ := Real.sqrt 2 - 1
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
  have hμ_inv : μ⁻¹ = Real.sqrt 2 + 1 := by
    dsimp only [μ]
    rw [inv_eq_iff_eq_inv.mpr]
    have hprod : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by nlinarith
    exact eq_inv_of_mul_eq_one_left hprod
  have hxs_pos : 0 < xs := by dsimp only [xs]; linarith
  have hxs_lt1 : xs < 1 := by dsimp only [xs]; linarith
  let x : ℕ → ℝ := fun k =>
    (xs + (1 - xs) * μ ^ ((d : ℤ) + 1 - 2 * (k : ℤ))) / (1 + μ ^ ((d : ℤ) + 1 - 2 * (k : ℤ)))
  have hlb := czd_chain_lower_bound hd α (by dsimp only [α]; linarith) (by dsimp only [α]; linarith) x
    (by
      intro k _ _
      dsimp only [x]
      have hp : 0 < μ ^ ((d : ℤ) + 1 - 2 * (k : ℤ)) := zpow_pos hμ_pos _
      exact div_pos (by nlinarith) (by linarith))
    (by
      intro k _ _
      dsimp only [x]
      have hp : 0 < μ ^ ((d : ℤ) + 1 - 2 * (k : ℤ)) := zpow_pos hμ_pos _
      rw [div_lt_one (by linarith)]
      nlinarith)
    (by
      intro k _ _
      dsimp only [x]
      let p : ℝ := μ ^ ((d : ℤ) + 1 - 2 * (k : ℤ))
      have hp : 0 < p := zpow_pos hμ_pos _
      have hp_next : μ ^ ((d : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)) = μ ^ (-2 : ℤ) * p := by
        dsimp only [p]
        rw [← zpow_add₀ (ne_of_gt hμ_pos)]
        congr 1; push_cast; ring
      rw [hp_next]
      have hμm2 : μ ^ (-2 : ℤ) = 3 + 2 * Real.sqrt 2 := by
        rw [zpow_neg, zpow_two, ← sq, ← inv_pow, hμ_inv]
        nlinarith [hsq2]
      have hdenom1 : 0 < 1 + p := by linarith
      have hdenom2 : 0 < 1 + μ ^ (-2 : ℤ) * p := by rw [hμm2]; nlinarith
      have h1sub : 1 - (xs + (1 - xs) * (μ ^ (-2 : ℤ) * p)) / (1 + μ ^ (-2 : ℤ) * p) =
          ((1 - xs) + xs * (μ ^ (-2 : ℤ) * p)) / (1 + μ ^ (-2 : ℤ) * p) := by
        field_simp [ne_of_gt hdenom2]; ring
      rw [h1sub, div_mul_div_comm, le_div_iff₀ (mul_pos hdenom1 hdenom2)]
      rw [hμm2]
      change (α ^ 2) * ((1 + p) * (1 + (3 + 2 * Real.sqrt 2) * p)) ≤
        (xs + (1 - xs) * p) * (1 - xs + xs * ((3 + 2 * Real.sqrt 2) * p))
      dsimp only [α, xs]
      have heq_chain : (Real.sqrt 2 / 4) ^ 2 * ((1 + p) * (1 + (3 + 2 * Real.sqrt 2) * p)) =
          ((2 - Real.sqrt 2) / 4 + (1 - (2 - Real.sqrt 2) / 4) * p) *
            (1 - (2 - Real.sqrt 2) / 4 + (2 - Real.sqrt 2) / 4 * ((3 + 2 * Real.sqrt 2) * p)) := by
        have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
        ring_nf; rw [hsq3, hsq2]; ring
      exact le_of_eq heq_chain)
    (by
      intro k hk1 hk2
      dsimp only [x]
      have hexp : ((d : ℤ) + 1 - 2 * ((d + 1 - k : ℕ) : ℤ)) = -((d : ℤ) + 1 - 2 * (k : ℤ)) := by
        have hk_le : k ≤ d + 1 := by omega
        rw [Nat.cast_sub hk_le]; push_cast; ring
      rw [hexp, zpow_neg]
      let p : ℝ := μ ^ ((d : ℤ) + 1 - 2 * (k : ℤ))
      have hp : 0 < p := zpow_pos hμ_pos _
      have hpne : p ≠ 0 := ne_of_gt hp
      have h1p : 1 + p ≠ 0 := by linarith
      have h1pinv : 1 + p⁻¹ ≠ 0 := by positivity
      field_simp [hpne, h1p, h1pinv]; ring)
    (by
      dsimp only [x, α]
      let p2 : ℝ := μ ^ ((d : ℤ) + 1 - 2 * ((2 : ℕ) : ℤ))
      have hp2 : 0 < p2 := zpow_pos hμ_pos _
      have hp2_le1 : p2 ≤ 1 := by
        dsimp only [p2]
        have he : (d : ℤ) + 1 - 2 * ((2 : ℕ) : ℤ) = ((d - 3 : ℕ) : ℤ) := by omega
        rw [he, zpow_natCast]
        exact pow_le_one₀ (le_of_lt hμ_pos) (by dsimp only [μ]; linarith)
      have h1mx2 : 1 - (xs + (1 - xs) * p2) / (1 + p2) = ((1 - xs) + xs * p2) / (1 + p2) := by
        field_simp [show (1 + p2) ≠ 0 by linarith]; ring
      change 0 < (1 / 2 : ℝ) * (1 - Real.sqrt 2 / 4 - (Real.sqrt 2 / 4) ^ 2 / (1 - (xs + (1 - xs) * p2) / (1 + p2)))
      rw [h1mx2]
      have hdenom : 0 < (1 - xs) + xs * p2 := by nlinarith
      have hα2 : (Real.sqrt 2 / 4) ^ 2 = 1 / 8 := by nlinarith
      rw [hα2]
      have hfrac : (1 / 8 : ℝ) / (((1 - xs) + xs * p2) / (1 + p2)) ≤ 1 / 2 := by
        rw [div_div_eq_mul_div, div_le_iff₀ hdenom]
        dsimp only [xs]; nlinarith
      linarith)
  -- Algebraically simplify 3 + α - α² / (1 - x 2) to the Chebyshev formula
  have heq : 3 + α - α ^ 2 / (1 - x 2) =
      (5 + Real.sqrt 2) / 2 - (Real.sqrt 2 / 2) / ((Real.sqrt 2 + 1) ^ (d - 1) + 1) := by
    dsimp only [x, α]
    let p2 : ℝ := μ ^ ((d : ℤ) + 1 - 2 * ((2 : ℕ) : ℤ))
    have hp2_pos : 0 < p2 := zpow_pos hμ_pos _
    have hpow_rel : (Real.sqrt 2 + 1) ^ (d - 1) = (3 + 2 * Real.sqrt 2) * p2⁻¹ := by
      have hd1 : d - 1 = 2 + (d - 3) := by omega
      rw [hd1, pow_add]
      have hsq : (Real.sqrt 2 + 1) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith
      rw [hsq]
      congr 1
      dsimp only [p2]
      have he : (d : ℤ) + 1 - 2 * ((2 : ℕ) : ℤ) = ((d - 3 : ℕ) : ℤ) := by omega
      rw [he, zpow_natCast, ← inv_pow, hμ_inv]
    rw [hpow_rel]
    have h1p2 : 1 + p2 ≠ 0 := by linarith
    have hp2_ne : p2 ≠ 0 := ne_of_gt hp2_pos
    have h1mx2 : 1 - (xs + (1 - xs) * p2) / (1 + p2) = ((1 - xs) + xs * p2) / (1 + p2) := by
      field_simp [h1p2]; ring
    change 3 + Real.sqrt 2 / 4 - (Real.sqrt 2 / 4) ^ 2 / (1 - (xs + (1 - xs) * p2) / (1 + p2)) =
      (5 + Real.sqrt 2) / 2 - (Real.sqrt 2 / 2) / ((3 + 2 * Real.sqrt 2) * p2⁻¹ + 1)
    rw [h1mx2]
    have hd1_ne : (1 - xs) + xs * p2 ≠ 0 := by nlinarith
    have hd2_ne : (3 + 2 * Real.sqrt 2) * p2⁻¹ + 1 ≠ 0 := by positivity
    dsimp only [xs]
    have hd1_ne' : 4 - (2 - Real.sqrt 2) + (2 - Real.sqrt 2) * p2 ≠ 0 := by nlinarith
    have hd2_ne' : 3 + 2 * Real.sqrt 2 + p2 ≠ 0 := by nlinarith
    field_simp [h1p2, hp2_ne, hd1_ne, hd2_ne, hd1_ne', hd2_ne']
    have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
    ring_nf; rw [hsq3, hsq2]; ring
  rwa [heq] at hlb

lemma chebyshev_limit_ge : (3.207106 : ℝ) ≤ (5 + Real.sqrt 2) / 2 := by
  have h : (1.414212 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end GeneralChainCertificate

section Theorem4d

/-- Every complex number in the closed unit disk is the midpoint of two unit-modulus numbers. -/
lemma complex_unit_disk_midpoint (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u₁ u₂ : ℂ, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ z = (2 : ℂ)⁻¹ * (u₁ + u₂) := by
  by_cases h0 : z = 0
  · subst h0
    refine ⟨1, -1, norm_one, by simp, by ring⟩
  · let r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr h0
    have hr_le1 : r ≤ 1 := hz
    let e : ℂ := z / (r : ℂ)
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
        div_self (ne_of_gt hr_pos)]
    let s : ℝ := Real.sqrt (1 - r ^ 2)
    have hs_sq : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
    let w₁ : ℂ := (r : ℂ) + Complex.I * (s : ℂ)
    let w₂ : ℂ := (r : ℂ) - Complex.I * (s : ℂ)
    have hw1 : ‖w₁‖ = 1 := by
      have hsq : ‖w₁‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [w₁, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
        nlinarith [hs_sq]
      nlinarith [norm_nonneg w₁]
    have hw2 : ‖w₂‖ = 1 := by
      have hsq : ‖w₂‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [w₂, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
        nlinarith [hs_sq]
      nlinarith [norm_nonneg w₂]
    refine ⟨e * w₁, e * w₂, by rw [norm_mul, he_norm, hw1, mul_one],
      by rw [norm_mul, he_norm, hw2, mul_one], ?_⟩
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    dsimp only [e, w₁, w₂]
    field_simp [hrne]; ring

/-- Every diagonal entry of a unitary matrix has modulus at most `1`. -/
lemma unitary_diag_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : IsUnitary U) (i : ι) : ‖U i i‖ ≤ 1 := by
  have h1 : (Uᴴ * U) i i = 1 := by rw [hU]; simp
  have hre : ((Uᴴ * U) i i).re = 1 := by rw [h1]; simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at hre
  have hterm : ∀ j : ι, (star (U j i) * U j i).re = ‖U j i‖ ^ 2 := by
    intro j; rw [complex_star_mul_self]; norm_cast
  simp_rw [hterm] at hre
  have hle : ‖U i i‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖U j i‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i i)]

/-- Key trigonometric sum bound (both parities unified via telescoping):
    for every `d ≥ 2` and `α : ℝ`, `∑_{b=0}^{d-1} |cos(α + π b / d)| ≤ 1 / sin(π / (2d))`. -/
lemma sum_abs_cos_arithmetic_le {d : ℕ} (hd : 2 ≤ d) (α : ℝ) :
    ∑ b : Fin d, |Real.cos (α + Real.pi * (b.val : ℝ) / (d : ℝ))| ≤
      (Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpi : 0 < Real.pi := Real.pi_pos
  let δ : ℝ := Real.pi / (d : ℝ)
  have hδ_pos : 0 < δ := div_pos hpi hd_pos
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (d : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have : (2 : ℝ) * (d : ℝ) ≥ 4 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
  -- Shift α modulo δ into [-π/2, -π/2 + δ)
  let m : ℤ := ⌊(α + Real.pi / 2) / δ⌋
  let θ : ℝ := α - (m : ℝ) * δ
  have hθ_lo : -Real.pi / 2 ≤ θ := by
    have hfl : ((m : ℝ)) ≤ (α + Real.pi / 2) / δ := Int.floor_le _
    have := mul_le_mul_of_nonneg_right hfl (le_of_lt hδ_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at this
    dsimp only [θ]; linarith
  have hθ_hi : θ < -Real.pi / 2 + δ := by
    have hfl : (α + Real.pi / 2) / δ < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have := mul_lt_mul_of_pos_right hfl hδ_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at this
    dsimp only [θ]; linarith
  -- Reindex Fin d by b ↦ (b + m) mod d, preserving |cos| since |cos(x + k π)| = |cos x|
  have habs_cos_add_int_pi : ∀ (x : ℝ) (q : ℤ), |Real.cos (x + (q : ℝ) * Real.pi)| = |Real.cos x| := by
    intro x q
    rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  let f : Fin d → Fin d := fun b =>
    ⟨Int.toNat (((b.val : ℤ) + m) % (d : ℤ)), by
      have hmod_nn : 0 ≤ ((b.val : ℤ) + m) % (d : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast (by omega : d ≠ 0))
      have hmod_lt : ((b.val : ℤ) + m) % (d : ℤ) < (d : ℤ) :=
        Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < d))
      omega⟩
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro b₁ b₂ h
    have hval : (((b₁.val : ℤ) + m) % (d : ℤ)) = (((b₂.val : ℤ) + m) % (d : ℤ)) := by
      have h1 : Int.toNat (((b₁.val : ℤ) + m) % (d : ℤ)) = Int.toNat (((b₂.val : ℤ) + m) % (d : ℤ)) :=
        congr_arg Fin.val h
      have hnn1 : 0 ≤ ((b₁.val : ℤ) + m) % (d : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast (by omega : d ≠ 0))
      have hnn2 : 0 ≤ ((b₂.val : ℤ) + m) % (d : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast (by omega : d ≠ 0))
      omega
    have hdvd : (d : ℤ) ∣ ((b₁.val : ℤ) - (b₂.val : ℤ)) := by
      refine ⟨((b₁.val : ℤ) + m) / (d : ℤ) - ((b₂.val : ℤ) + m) / (d : ℤ), ?_⟩
      have h1 := Int.mul_ediv_add_emod ((b₁.val : ℤ) + m) (d : ℤ)
      have h2 := Int.mul_ediv_add_emod ((b₂.val : ℤ) + m) (d : ℤ)
      linarith
    rcases hdvd with ⟨q, hq⟩
    have hb1 : (b₁.val : ℤ) < d := by exact_mod_cast b₁.isLt
    have hb2 : (b₂.val : ℤ) < d := by exact_mod_cast b₂.isLt
    have hq0 : q = 0 := by nlinarith
    have heq : (b₁.val : ℤ) = (b₂.val : ℤ) := by nlinarith
    exact Fin.ext (by exact_mod_cast heq)
  have hreindex : ∑ b : Fin d, |Real.cos (α + Real.pi * (b.val : ℝ) / (d : ℝ))| =
      ∑ k : Fin d, Real.cos (θ + (k.val : ℝ) * δ) := by
    rw [← Equiv.sum_comp (Equiv.ofBijective f hf_bij) (fun k => Real.cos (θ + (k.val : ℝ) * δ))]
    refine Finset.sum_congr rfl fun b _ => ?_
    let q : ℤ := ((b.val : ℤ) + m) / (d : ℤ)
    have hmod_nn : 0 ≤ ((b.val : ℤ) + m) % (d : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (by omega : d ≠ 0))
    have hdiv : ((b.val : ℤ) + m) = (d : ℤ) * q + ((b.val : ℤ) + m) % (d : ℤ) :=
      (Int.mul_ediv_add_emod _ _).symm
    have hfval : ((f b).val : ℝ) = ((((b.val : ℤ) + m) % (d : ℤ) : ℤ) : ℝ) := by
      dsimp only [f]
      exact_mod_cast Int.toNat_of_nonneg hmod_nn
    have harg : α + Real.pi * (b.val : ℝ) / (d : ℝ) =
        (θ + ((f b).val : ℝ) * δ) + (q : ℝ) * Real.pi := by
      rw [hfval]
      have hdivR : ((b.val : ℝ) + (m : ℝ)) = (d : ℝ) * (q : ℝ) + ((((b.val : ℤ) + m) % (d : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hdiv
      dsimp only [θ, δ]
      field_simp [ne_of_gt hd_pos]
      nlinarith
    rw [harg, habs_cos_add_int_pi]
    have hcos_nn : 0 ≤ Real.cos (θ + ((f b).val : ℝ) * δ) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have : (0 : ℝ) ≤ ((f b).val : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hδ_pos)
        linarith
      · have hflt : ((f b).val : ℝ) ≤ (d : ℝ) - 1 := by
          have : (f b).val + 1 ≤ d := (f b).isLt
          have : ((f b).val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
          linarith
        have hdmul : (d : ℝ) * δ = Real.pi := mul_div_cancel₀ _ (ne_of_gt hd_pos)
        nlinarith
    exact abs_of_nonneg hcos_nn
  rw [hreindex]
  -- Telescope 2 * sin(δ/2) * ∑ cos(θ + k δ) = sin(θ + d δ - δ/2) - sin(θ - δ/2) = -2 sin(θ - δ/2) ≤ 2
  have htel : 2 * Real.sin (δ / 2) * ∑ k : Fin d, Real.cos (θ + (k.val : ℝ) * δ) =
      -2 * Real.sin (θ - δ / 2) := by
    rw [Finset.mul_sum]
    have hstep : ∀ k : Fin d,
        2 * Real.sin (δ / 2) * Real.cos (θ + (k.val : ℝ) * δ) =
        Real.sin (θ + ((k.val + 1 : ℕ) : ℝ) * δ - δ / 2) - Real.sin (θ + (k.val : ℝ) * δ - δ / 2) := by
      intro k
      have h1 : θ + ((k.val + 1 : ℕ) : ℝ) * δ - δ / 2 = (θ + (k.val : ℝ) * δ) + δ / 2 := by
        push_cast; ring
      have h2 : θ + (k.val : ℝ) * δ - δ / 2 = (θ + (k.val : ℝ) * δ) - δ / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      Real.sin (θ + ((k + 1 : ℕ) : ℝ) * δ - δ / 2) - Real.sin (θ + (k : ℝ) * δ - δ / 2))]
    rw [Finset.sum_range_sub (fun k : ℕ => Real.sin (θ + (k : ℝ) * δ - δ / 2)) d]
    have hdδ : (d : ℝ) * δ = Real.pi := mul_div_cancel₀ _ (ne_of_gt hd_pos)
    have harg : θ + (d : ℝ) * δ - δ / 2 = (θ - δ / 2) + Real.pi := by linarith
    rw [harg, Real.sin_add_pi, Nat.cast_zero, zero_mul, add_zero]
    ring
  have hδ2 : δ / 2 = Real.pi / (2 * (d : ℝ)) := by dsimp only [δ]; ring
  rw [hδ2] at htel
  have hle2 : 2 * Real.sin (Real.pi / (2 * (d : ℝ))) * ∑ k : Fin d, Real.cos (θ + (k.val : ℝ) * δ) ≤ 2 := by
    rw [htel]
    have := Real.neg_one_le_sin (θ - Real.pi / (2 * (d : ℝ)))
    linarith
  rw [inv_eq_one_div, le_div_iff₀ hsin_pos]
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 4(d) (Product-unitary overlap bound):** For every `d ≥ 2` and every product
    unitary `V ⊗ W` on `ℂ² ⊗ ℂᵈ`, `‖⟨CZ_d, V ⊗ W⟩_HS‖ ≤ (d sin(π / (2d)))⁻¹`. -/
theorem thm_czd_overlap_bound {d : ℕ} (hd : 2 ≤ d)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (W : Matrix (Fin d) (Fin d) ℂ)
    (hV : IsUnitary V) (hW : IsUnitary W) :
    ‖hsInner (czGate d) (kron V W)‖ ≤ ((d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcard : (Fintype.card (Fin 2 × Fin d) : ℝ) = 2 * (d : ℝ) := by
    simp [Fintype.card_prod]
  -- Expand hsInner (czGate d) (kron V W) = (1/(2d)) ∑_b W_{bb} (V_{00} + ω_d^{-b} V_{11})
  have hexp : hsInner (czGate d) (kron V W) =
      (((2 * (d : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ b : Fin d, W b b * (V 0 0 + star (omegaD d ^ b.val) * V 1 1) := by
    dsimp only [hsInner]
    rw [hcard]
    push_cast
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, czGate, diagUnitary, kron, Matrix.of_apply,
      Matrix.diagonal_apply]
    have hdiag_a : ∀ (a : Fin 2) (b : Fin d),
        ∑ a' : Fin 2, ∑ b' : Fin d,
          star (if (a', b') = (a, b) then (if a' = 0 then (1 : ℂ) else
            Complex.exp (2 * Real.pi * Complex.I * (b'.val : ℂ) / (d : ℂ))) else 0) *
          (V a' a * W b' b) =
        star (if a = 0 then (1 : ℂ) else omegaD d ^ b.val) * (V a a * W b b) := by
      intro a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]
          congr 2
          by_cases ha : a = 0
          · simp [ha]
          · simp only [ha, ↓reduceIte, omegaD, ← Complex.exp_nat_mul]
            congr 1; ring
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => by simp [ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hs00 : ∑ x : Fin d, star (if ((0 : Fin 2), x) = (0, b) then
        if True then (1 : ℂ) else Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (d : ℂ)) else 0) *
        (V 0 0 * W x b) = V 0 0 * W b b := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hs10 : ∑ x : Fin d, star (if ((1 : Fin 2), x) = (0, b) then
        if (1 : Fin 2) = 0 then (1 : ℂ) else Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (d : ℂ)) else 0) *
        (V 1 0 * W x b) = 0 := Finset.sum_eq_zero fun x _ => by simp
    have hs01 : ∑ x : Fin d, star (if ((0 : Fin 2), x) = (1, b) then
        if True then (1 : ℂ) else Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (d : ℂ)) else 0) *
        (V 0 1 * W x b) = 0 := Finset.sum_eq_zero fun x _ => by simp
    have hs11 : ∑ x : Fin d, star (if ((1 : Fin 2), x) = (1, b) then
        if (1 : Fin 2) = 0 then (1 : ℂ) else Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (d : ℂ)) else 0) *
        (V 1 1 * W x b) = star (omegaD d ^ b.val) * (V 1 1 * W b b) := by
      rw [Finset.sum_eq_single b]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [↓reduceIte, h10, omegaD, ← Complex.exp_nat_mul]
        congr 2; ring
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hs00, hs10, hs01, hs11]; ring
  rw [hexp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- Bound by (1/(2d)) ∑_b ‖V 0 0 + star (ω_d^b) V 1 1‖
  have hW_le : ∀ b : Fin d, ‖W b b‖ ≤ 1 := unitary_diag_norm_le_one W hW
  have hV0_le : ‖V 0 0‖ ≤ 1 := unitary_diag_norm_le_one V hV 0
  have hV1_le : ‖V 1 1‖ ≤ 1 := unitary_diag_norm_le_one V hV 1
  -- Write V 0 0 = (u1 + u2)/2 and V 1 1 = (v1 + v2)/2 with unit modulus
  rcases complex_unit_disk_midpoint (V 0 0) hV0_le with ⟨u₁, u₂, hu₁, hu₂, hV0_eq⟩
  rcases complex_unit_disk_midpoint (V 1 1) hV1_le with ⟨v₁, v₂, hv₁, hv₂, hV1_eq⟩
  -- For any unit-modulus u, v, ∑_b ‖u + star(ω_d^b) v‖ ≤ 2 / sin(π/(2d))
  have hunit_sum : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
      ∑ b : Fin d, ‖u + star (omegaD d ^ b.val) * v‖ ≤
        2 * (Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ := by
    intro u v hu hv
    let z : ℂ := v / u
    have hz_norm : ‖z‖ = 1 := by dsimp only [z]; rw [norm_div, hu, hv, div_one]
    have hz_exp : ∃ t : ℝ, z = Complex.exp (Complex.I * (t : ℂ)) := by
      refine ⟨Complex.arg z, ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz_norm, Complex.ofReal_one, one_mul, mul_comm] at this
      exact this.symm
    rcases hz_exp with ⟨t, ht⟩
    have hterm : ∀ b : Fin d,
        ‖u + star (omegaD d ^ b.val) * v‖ =
        2 * |Real.cos (-(t / 2) + Real.pi * (b.val : ℝ) / (d : ℝ))| := by
      intro b
      have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
      have hfac : u + star (omegaD d ^ b.val) * v = u * (1 + star (omegaD d ^ b.val) * z) := by
        dsimp only [z]; field_simp [hu_ne]
      rw [hfac, norm_mul, hu, one_mul, ht]
      -- star(ω_d^b) * exp(I t) = exp(I (t - 2π b / d))
      let φ : ℝ := t - 2 * Real.pi * (b.val : ℝ) / (d : ℝ)
      have hexp_eq : star (omegaD d ^ b.val) * Complex.exp (Complex.I * (t : ℂ)) =
          Complex.exp (Complex.I * (φ : ℂ)) := by
        dsimp only [omegaD, φ]
        rw [← Complex.exp_nat_mul, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_div₀, map_ofNat, Complex.conj_natCast, Complex.conj_ofReal,
          Complex.conj_I]
        push_cast; ring
      rw [hexp_eq]
      -- ‖1 + exp(I φ)‖ = 2 |cos(φ/2)| = 2 |cos(-φ/2)|
      have hcos_norm : ‖(1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ))‖ = 2 * |Real.cos (φ / 2)| := by
        have h1 : (1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ)) =
            Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((-(φ / 2) : ℝ) : ℂ)) + Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))) := by
          rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
          have ha : Complex.I * ((φ / 2 : ℝ) : ℂ) + Complex.I * ((-(φ / 2) : ℝ) : ℂ) = 0 := by
            push_cast; ring
          have hb : Complex.I * ((φ / 2 : ℝ) : ℂ) + Complex.I * ((φ / 2 : ℝ) : ℂ) = Complex.I * (φ : ℂ) := by
            push_cast; ring
          rw [ha, hb, Complex.exp_zero]
        have h2 : Complex.exp (Complex.I * ((-(φ / 2) : ℝ) : ℂ)) + Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) =
            ((2 * Real.cos (φ / 2) : ℝ) : ℂ) := by
          rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I]
          simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_cos]
          ring
        rw [h1, h2, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hcos_norm, ← Real.cos_neg]
      congr 2; dsimp only [φ]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_abs_cos_arithmetic_le hd (-(t / 2))) (by norm_num)
  have hsum_bound : ‖∑ b : Fin d, W b b * (V 0 0 + star (omegaD d ^ b.val) * V 1 1)‖ ≤
      2 * (Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ := by
    calc ‖∑ b : Fin d, W b b * (V 0 0 + star (omegaD d ^ b.val) * V 1 1)‖
        ≤ ∑ b : Fin d, ‖W b b * (V 0 0 + star (omegaD d ^ b.val) * V 1 1)‖ := norm_sum_le _ _
      _ ≤ ∑ b : Fin d, ‖V 0 0 + star (omegaD d ^ b.val) * V 1 1‖ := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          calc ‖W b b‖ * ‖V 0 0 + star (omegaD d ^ b.val) * V 1 1‖
              ≤ 1 * ‖V 0 0 + star (omegaD d ^ b.val) * V 1 1‖ :=
                mul_le_mul_of_nonneg_right (hW_le b) (norm_nonneg _)
            _ = ‖V 0 0 + star (omegaD d ^ b.val) * V 1 1‖ := one_mul _
      _ ≤ (1 / 4 : ℝ) * (∑ b : Fin d, ‖u₁ + star (omegaD d ^ b.val) * v₁‖ +
            ∑ b : Fin d, ‖u₁ + star (omegaD d ^ b.val) * v₂‖ +
            ∑ b : Fin d, ‖u₂ + star (omegaD d ^ b.val) * v₁‖ +
            ∑ b : Fin d, ‖u₂ + star (omegaD d ^ b.val) * v₂‖) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          have h4 : V 0 0 + star (omegaD d ^ b.val) * V 1 1 =
              (4 : ℂ)⁻¹ * ((u₁ + star (omegaD d ^ b.val) * v₁) +
                (u₁ + star (omegaD d ^ b.val) * v₂) +
                (u₂ + star (omegaD d ^ b.val) * v₁) +
                (u₂ + star (omegaD d ^ b.val) * v₂)) := by
            rw [hV0_eq, hV1_eq]; ring
          rw [h4, norm_mul]
          have hnorm4 : ‖(4 : ℂ)⁻¹‖ = (1 / 4 : ℝ) := by norm_num
          rw [hnorm4]
          have htri : ‖(u₁ + star (omegaD d ^ b.val) * v₁) + (u₁ + star (omegaD d ^ b.val) * v₂) +
              (u₂ + star (omegaD d ^ b.val) * v₁) + (u₂ + star (omegaD d ^ b.val) * v₂)‖ ≤
              ‖u₁ + star (omegaD d ^ b.val) * v₁‖ + ‖u₁ + star (omegaD d ^ b.val) * v₂‖ +
              ‖u₂ + star (omegaD d ^ b.val) * v₁‖ + ‖u₂ + star (omegaD d ^ b.val) * v₂‖ := by
            have h1 := norm_add_le ((u₁ + star (omegaD d ^ b.val) * v₁) + (u₁ + star (omegaD d ^ b.val) * v₂) +
              (u₂ + star (omegaD d ^ b.val) * v₁)) (u₂ + star (omegaD d ^ b.val) * v₂)
            have h2 := norm_add_le ((u₁ + star (omegaD d ^ b.val) * v₁) + (u₁ + star (omegaD d ^ b.val) * v₂))
              (u₂ + star (omegaD d ^ b.val) * v₁)
            have h3 := norm_add_le (u₁ + star (omegaD d ^ b.val) * v₁) (u₁ + star (omegaD d ^ b.val) * v₂)
            linarith
          exact mul_le_mul_of_nonneg_left htri (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (2 * (Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ +
            2 * (Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ +
            2 * (Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ +
            2 * (Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹) := by
          have h11 := hunit_sum u₁ v₁ hu₁ hv₁
          have h12 := hunit_sum u₁ v₂ hu₁ hv₂
          have h21 := hunit_sum u₂ v₁ hu₂ hv₁
          have h22 := hunit_sum u₂ v₂ hu₂ hv₂
          linarith
      _ = 2 * (Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ := by ring
  calc (2 * (d : ℝ))⁻¹ * ‖∑ b : Fin d, W b b * (V 0 0 + star (omegaD d ^ b.val) * V 1 1)‖
      ≤ (2 * (d : ℝ))⁻¹ * (2 * (Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = ((d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ := by
        rw [mul_inv, mul_inv]; ring

/-- Concavity bound: `d sin(π / (2d))` is increasing for `d ≥ 2`, giving `≥ √2` for `d ≥ 2`
    and `≥ 3/2` for `d ≥ 3`. -/
lemma czd_d_sin_mono {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hle : d₁ ≤ d₂) :
    (d₁ : ℝ) * Real.sin (Real.pi / (2 * (d₁ : ℝ))) ≤
      (d₂ : ℝ) * Real.sin (Real.pi / (2 * (d₂ : ℝ))) := by
  have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  let x₁ : ℝ := Real.pi / (2 * (d₁ : ℝ))
  let x₂ : ℝ := Real.pi / (2 * (d₂ : ℝ))
  have hx1_mem : x₁ ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨by positivity, ?_⟩
    dsimp only [x₁]
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
    nlinarith [Real.pi_pos]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, le_of_lt Real.pi_pos⟩
  let t : ℝ := (d₁ : ℝ) / (d₂ : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hd2_pos).mpr (by exact_mod_cast hle)
  have hconv := strictConcaveOn_sin_Icc.concaveOn
  have hconv_pt := hconv.2 h0_mem hx1_mem (sub_nonneg.mpr ht1) ht0 (by ring)
  have hx2_eq : (1 - t) • (0 : ℝ) + t • x₁ = x₂ := by
    dsimp only [t, x₁, x₂]
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]
  rw [hx2_eq, Real.sin_zero] at hconv_pt
  simp only [smul_eq_mul, mul_zero, zero_add] at hconv_pt
  have hmul := mul_le_mul_of_nonneg_left hconv_pt (le_of_lt hd2_pos)
  have hsimp : (d₂ : ℝ) * (t * Real.sin x₁) = (d₁ : ℝ) * Real.sin x₁ := by
    dsimp only [t]; field_simp [ne_of_gt hd2_pos]
  linarith

lemma czd_d_sin_ge_sqrt2 {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt 2 ≤ (d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))) := by
  have h2 := czd_d_sin_mono (d₁ := 2) (d₂ := d) le_rfl hd
  have hval : ((2 : ℕ) : ℝ) * Real.sin (Real.pi / (2 * ((2 : ℕ) : ℝ))) = Real.sqrt 2 := by
    have : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by push_cast; ring
    rw [this, Real.sin_pi_div_four]; push_cast; ring
  linarith

lemma czd_d_sin_ge_three_halves {d : ℕ} (hd : 3 ≤ d) :
    (3 / 2 : ℝ) ≤ (d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))) := by
  have h3 := czd_d_sin_mono (d₁ := 3) (d₂ := d) (by norm_num) hd
  have hval : ((3 : ℕ) : ℝ) * Real.sin (Real.pi / (2 * ((3 : ℕ) : ℝ))) = 3 / 2 := by
    have : Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 := by push_cast; ring
    rw [this, Real.sin_pi_div_six]; push_cast; ring
  linarith

private def finAddEquiv (d : ℕ) (hd : 0 < d) (m : ℕ) (hm : m < d) : Fin d ≃ Fin d :=
  { toFun := fun k => ⟨(k.val + m) % d, Nat.mod_lt _ hd⟩
    invFun := fun k => ⟨(k.val + (d - m)) % d, Nat.mod_lt _ hd⟩
    left_inv := fun k => Fin.ext (by
      dsimp only; have hk := k.isLt
      rw [Nat.mod_add_mod, show k.val + m + (d - m) = k.val + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk])
    right_inv := fun k => Fin.ext (by
      dsimp only; have hk := k.isLt
      rw [Nat.mod_add_mod, show k.val + (d - m) + m = k.val + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]) }

private lemma diag_isUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (hf : ∀ i, star (f i) * f i = 1) :
    IsUnitary (Matrix.diagonal f) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
    · simpa [Complex.star_def] using hf i
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxi : x = i
    · subst hxi; simp [hij]
    · simp [hxi]

private lemma div_norm_unit (z : ℂ) (hz : z ≠ 0) :
    star (z / (‖z‖ : ℂ)) * (z / (‖z‖ : ℂ)) = 1 := by
  have hzn_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hden_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos hzn_pos))
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    div_mul_div_comm, complex_star_mul_self]
  have hmul : (‖z‖ : ℂ) * (‖z‖ : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, ← Complex.ofReal_pow, div_self hden_ne]

private lemma exp_neg_mul_phase_div_norm (θ ψ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) *
      (((1 : ℂ) + Complex.exp (Complex.I * ((θ : ℂ) + (ψ : ℂ)))) /
       (‖(1 : ℂ) + Complex.exp (Complex.I * ((θ : ℂ) + (ψ : ℂ)))‖ : ℂ)) =
    Complex.exp (Complex.I * (ψ : ℂ)) *
      star (((1 : ℂ) + Complex.exp (Complex.I * ((θ : ℂ) + (ψ : ℂ)))) /
        (‖(1 : ℂ) + Complex.exp (Complex.I * ((θ : ℂ) + (ψ : ℂ)))‖ : ℂ)) := by
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, map_add, map_one, ← Complex.exp_conj,
    map_mul, Complex.conj_I, map_add, Complex.conj_ofReal, Complex.conj_ofReal,
    ← mul_div_assoc, ← mul_div_assoc]
  have hnum : Complex.exp (-Complex.I * (θ : ℂ)) * (1 + Complex.exp (Complex.I * ((θ : ℂ) + (ψ : ℂ)))) =
      Complex.exp (Complex.I * (ψ : ℂ)) * (1 + Complex.exp (-Complex.I * ((θ : ℂ) + (ψ : ℂ)))) := by
    rw [mul_add (Complex.exp (-Complex.I * (θ : ℂ))), mul_add (Complex.exp (Complex.I * (ψ : ℂ))),
      mul_one, mul_one, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : -Complex.I * (θ : ℂ) + Complex.I * ((θ : ℂ) + (ψ : ℂ)) = Complex.I * (ψ : ℂ) := by ring
    have h2 : Complex.I * (ψ : ℂ) + -Complex.I * ((θ : ℂ) + (ψ : ℂ)) = -Complex.I * (θ : ℂ) := by ring
    rw [h1, h2, add_comm]
  rw [hnum]

set_option maxHeartbeats 800000 in
/-- Explicit `d`-term optimal-`ℓ₁` product-unitary decomposition of `CZ_d` (`d ≥ 2`),
    achieving `‖c‖₁ = d sin(π / (2d))` and `2‖c‖₁² - ‖c‖₂² = (2d² - d) sin²(π / (2d))`. -/
lemma czd_exact_product_decomp {d : ℕ} (hd : 2 ≤ d) :
    ∃ (c : Fin d → ℂ) (V : Fin d → Matrix (Fin 2) (Fin 2) ℂ) (W : Fin d → Matrix (Fin d) (Fin d) ℂ),
      (∀ k, IsUnitary (V k) ∧ IsUnitary (W k)) ∧
      czGate d = ∑ k : Fin d, c k • kron (V k) (W k) ∧
      (∑ k : Fin d, ‖c k‖) = (d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))) ∧
      2 * (∑ k : Fin d, ‖c k‖) ^ 2 - ∑ k : Fin d, ‖c k‖ ^ 2 =
        (2 * (d : ℝ) ^ 2 - (d : ℝ)) * Real.sin (Real.pi / (2 * (d : ℝ))) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (d : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith [Real.pi_pos]
  let φ : Fin d → ℝ := fun k =>
    if d % 2 = 1 then 2 * Real.pi * (k.val : ℝ) / (d : ℝ)
    else (2 * (k.val : ℝ) + 1) * Real.pi / (d : ℝ)
  -- Helper: 1 + exp(I (φ k + 2π b / d)) ≠ 0 for all k, b (since φ k + 2π b / d ≢ π mod 2π)
  have hphase_ne : ∀ (k b : Fin d), (1 : ℂ) + Complex.exp (Complex.I * ((φ k : ℂ) +
      2 * Real.pi * (b.val : ℂ) / (d : ℂ))) ≠ 0 := by
    intro k b h0
    have hexp : Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ))) = -1 :=
      eq_neg_of_add_eq_zero_right h0
    have hexp_pi : Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ)) -
        Complex.I * Real.pi) = 1 := by
      rw [Complex.exp_sub, hexp, mul_comm Complex.I, Complex.exp_pi_mul_I]; norm_num
    rw [Complex.exp_eq_one_iff] at hexp_pi
    rcases hexp_pi with ⟨n, hn⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hreal : φ k + 2 * Real.pi * (b.val : ℝ) / (d : ℝ) - Real.pi = 2 * (n : ℝ) * Real.pi := by
      have h1 : Complex.I * (((φ k + 2 * Real.pi * (b.val : ℝ) / (d : ℝ) - Real.pi : ℝ) : ℂ)) =
          Complex.I * (((2 * (n : ℝ) * Real.pi : ℝ) : ℂ)) := by
        push_cast; linear_combination hn
      exact Complex.ofReal_injective (mul_left_cancel₀ hI h1)
    by_cases hodd : d % 2 = 1
    · dsimp only [φ] at hreal
      rw [if_pos hodd] at hreal
      have hmul : (2 * (k.val : ℝ) + 2 * (b.val : ℝ) - (d : ℝ)) * Real.pi =
          (2 * (n : ℝ) * (d : ℝ)) * Real.pi := by
        have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        have h1 : (d : ℝ) * (2 * Real.pi * (k.val : ℝ) / (d : ℝ) +
            2 * Real.pi * (b.val : ℝ) / (d : ℝ) - Real.pi) = (d : ℝ) * (2 * (n : ℝ) * Real.pi) :=
          congr_arg ((d : ℝ) * ·) hreal
        have h2 : (d : ℝ) * (2 * Real.pi * (k.val : ℝ) / (d : ℝ)) = 2 * Real.pi * (k.val : ℝ) :=
          mul_div_cancel₀ _ hdne
        have h3 : (d : ℝ) * (2 * Real.pi * (b.val : ℝ) / (d : ℝ)) = 2 * Real.pi * (b.val : ℝ) :=
          mul_div_cancel₀ _ hdne
        rw [mul_sub, mul_add, h2, h3] at h1
        linarith
      have hint_R : (2 * (k.val : ℝ) + 2 * (b.val : ℝ) - (d : ℝ)) = 2 * (n : ℝ) * (d : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero hmul
      have hint : (2 * (k.val : ℤ) + 2 * (b.val : ℤ) - (d : ℤ)) = 2 * n * (d : ℤ) := by
        exact_mod_cast hint_R
      have hmod2 : (2 * (k.val : ℤ) + 2 * (b.val : ℤ) - (d : ℤ)) % 2 = 0 := by
        rw [hint, mul_assoc]; exact Int.mul_emod_right 2 _
      omega
    · dsimp only [φ] at hreal
      rw [if_neg hodd] at hreal
      have hmul : (2 * (k.val : ℝ) + 1 + 2 * (b.val : ℝ) - (d : ℝ)) * Real.pi =
          (2 * (n : ℝ) * (d : ℝ)) * Real.pi := by
        have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        have h1 : (d : ℝ) * ((2 * (k.val : ℝ) + 1) * Real.pi / (d : ℝ) +
            2 * Real.pi * (b.val : ℝ) / (d : ℝ) - Real.pi) = (d : ℝ) * (2 * (n : ℝ) * Real.pi) :=
          congr_arg ((d : ℝ) * ·) hreal
        have h2 : (d : ℝ) * ((2 * (k.val : ℝ) + 1) * Real.pi / (d : ℝ)) = (2 * (k.val : ℝ) + 1) * Real.pi :=
          mul_div_cancel₀ _ hdne
        have h3 : (d : ℝ) * (2 * Real.pi * (b.val : ℝ) / (d : ℝ)) = 2 * Real.pi * (b.val : ℝ) :=
          mul_div_cancel₀ _ hdne
        rw [mul_sub, mul_add, h2, h3] at h1
        linarith
      have hint_R : (2 * (k.val : ℝ) + 1 + 2 * (b.val : ℝ) - (d : ℝ)) = 2 * (n : ℝ) * (d : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero hmul
      have hint : (2 * (k.val : ℤ) + 1 + 2 * (b.val : ℤ) - (d : ℤ)) = 2 * n * (d : ℤ) := by
        exact_mod_cast hint_R
      have hmod2 : (2 * (k.val : ℤ) + 1 + 2 * (b.val : ℤ) - (d : ℤ)) % 2 = 0 := by
        rw [hint, mul_assoc]; exact Int.mul_emod_right 2 _
      omega
  -- Define D k, W k, c k
  let s : ℝ := Real.sin (Real.pi / (2 * (d : ℝ)))
  let c : Fin d → ℂ := fun _ => (s : ℂ)
  let V : Fin d → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    Matrix.diagonal fun a => if a = 0 then 1 else Complex.exp (-Complex.I * (φ k : ℂ))
  let W : Fin d → Matrix (Fin d) (Fin d) ℂ := fun k =>
    Matrix.diagonal fun b =>
      let z := (1 : ℂ) + Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ)))
      z / (‖z‖ : ℂ)
  -- Helper: ∑_k (1 + exp(I (φ k + 2π b / d))) / ‖...‖ = 1 / s
  have hsum_W : ∀ b : Fin d,
      (∑ k : Fin d,
        let z := (1 : ℂ) + Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ)))
        z / (‖z‖ : ℂ)) = ((s⁻¹ : ℝ) : ℂ) := by
    intro b
    -- Step 1: Cyclic shift invariance k ↦ (k + b) mod d reduces to b = 0
    have hshift : (∑ k : Fin d,
        let z := (1 : ℂ) + Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ)))
        z / (‖z‖ : ℂ)) =
        ∑ k : Fin d,
          let z := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
          z / (‖z‖ : ℂ) := by
      let σ : Fin d ≃ Fin d := finAddEquiv d (by omega) b.val b.isLt
      rw [← Equiv.sum_comp σ (fun k =>
        let z := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
        z / (‖z‖ : ℂ))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp_eq : Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ))) =
          Complex.exp (Complex.I * (φ (σ k) : ℂ)) := by
        have hq : k.val + b.val = d * ((k.val + b.val) / d) + (k.val + b.val) % d :=
          (Nat.div_add_mod _ _).symm
        have hdiff : Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ)) =
            Complex.I * (φ (σ k) : ℂ) + (((k.val + b.val) / d : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [φ, σ, finAddEquiv]
          have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          have hqC : ((k.val : ℂ) + (b.val : ℂ)) =
              (d : ℂ) * (((k.val + b.val) / d : ℕ) : ℂ) + (((k.val + b.val) % d : ℕ) : ℂ) := by
            exact_mod_cast hq
          have hq2 := congr_arg (fun z : ℂ => Complex.I * (2 * (Real.pi : ℂ) * z / (d : ℂ))) hqC
          have hdivd : Complex.I * (2 * (Real.pi : ℂ) * ((d : ℂ) * (((k.val + b.val) / d : ℕ) : ℂ)) / (d : ℂ)) =
              (((k.val + b.val) / d : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            field_simp [hdne]
          split_ifs
          · simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
            calc Complex.I * (2 * (Real.pi : ℂ) * (k.val : ℂ) / (d : ℂ) + 2 * (Real.pi : ℂ) * (b.val : ℂ) / (d : ℂ))
                = Complex.I * (2 * (Real.pi : ℂ) * ((k.val : ℂ) + (b.val : ℂ)) / (d : ℂ)) := by ring
              _ = Complex.I * (2 * (Real.pi : ℂ) * ((d : ℂ) * (((k.val + b.val) / d : ℕ) : ℂ) +
                    (((k.val + b.val) % d : ℕ) : ℂ)) / (d : ℂ)) := hq2
              _ = Complex.I * (2 * (Real.pi : ℂ) * (((k.val + b.val) % d : ℕ) : ℂ) / (d : ℂ)) +
                    Complex.I * (2 * (Real.pi : ℂ) * ((d : ℂ) * (((k.val + b.val) / d : ℕ) : ℂ)) / (d : ℂ)) := by ring
              _ = _ := by rw [hdivd]; rfl
          · simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
              Complex.ofReal_ofNat, Complex.ofReal_natCast]
            calc Complex.I * ((2 * (k.val : ℂ) + 1) * (Real.pi : ℂ) / (d : ℂ) +
                    2 * (Real.pi : ℂ) * (b.val : ℂ) / (d : ℂ))
                = Complex.I * (2 * (Real.pi : ℂ) * ((k.val : ℂ) + (b.val : ℂ)) / (d : ℂ)) +
                    Complex.I * ((Real.pi : ℂ) / (d : ℂ)) := by ring
              _ = Complex.I * (2 * (Real.pi : ℂ) * ((d : ℂ) * (((k.val + b.val) / d : ℕ) : ℂ) +
                    (((k.val + b.val) % d : ℕ) : ℂ)) / (d : ℂ)) +
                    Complex.I * ((Real.pi : ℂ) / (d : ℂ)) := by rw [hq2]
              _ = Complex.I * ((2 * (((k.val + b.val) % d : ℕ) : ℂ) + 1) * (Real.pi : ℂ) / (d : ℂ)) +
                    Complex.I * (2 * (Real.pi : ℂ) * ((d : ℂ) * (((k.val + b.val) / d : ℕ) : ℂ)) / (d : ℂ)) := by ring
              _ = _ := by rw [hdivd]; rfl
        rw [hdiff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      simp only [hexp_eq]
    rw [hshift]
    -- Step 2: Negation involution pairs φ k with 2π - φ k, so z (τ k) = star (z k)
    let τ : Fin d ≃ Fin d :=
      if d % 2 = 1 then
        { toFun := fun k => ⟨(d - k.val) % d, Nat.mod_lt _ (by omega)⟩
          invFun := fun k => ⟨(d - k.val) % d, Nat.mod_lt _ (by omega)⟩
          left_inv := fun k => Fin.ext (by
            dsimp only; have hk := k.isLt
            by_cases hk0 : k.val = 0
            · simp [hk0]
            · have hlt : d - k.val < d := by omega
              rw [Nat.mod_eq_of_lt hlt, show d - (d - k.val) = k.val by omega, Nat.mod_eq_of_lt hk])
          right_inv := fun k => Fin.ext (by
            dsimp only; have hk := k.isLt
            by_cases hk0 : k.val = 0
            · simp [hk0]
            · have hlt : d - k.val < d := by omega
              rw [Nat.mod_eq_of_lt hlt, show d - (d - k.val) = k.val by omega, Nat.mod_eq_of_lt hk]) }
      else
        { toFun := fun k => ⟨d - 1 - k.val, by have hk := k.isLt; omega⟩
          invFun := fun k => ⟨d - 1 - k.val, by have hk := k.isLt; omega⟩
          left_inv := fun k => Fin.ext (by dsimp only; have hk := k.isLt; omega)
          right_inv := fun k => Fin.ext (by dsimp only; have hk := k.isLt; omega) }
    have hτ_exp : ∀ k : Fin d,
        Complex.exp (Complex.I * (φ (τ k) : ℂ)) = star (Complex.exp (Complex.I * (φ k : ℂ))) := by
      intro k
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      by_cases hodd : d % 2 = 1
      · dsimp only [τ, φ]
        simp only [hodd, ↓reduceIte, Equiv.coe_fn_mk, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.ofReal_natCast]
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · have hmod : (d - k.val) % d = d - k.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have hsub : Complex.I * (2 * Real.pi * ((d - k.val : ℕ) : ℂ) / (d : ℂ)) =
              -Complex.I * (2 * Real.pi * (k.val : ℂ) / (d : ℂ)) + 2 * Real.pi * Complex.I := by
            have hk_le : k.val ≤ d := le_of_lt k.isLt
            rw [Nat.cast_sub hk_le]
            field_simp [hdne]; ring
          rw [hsub, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · dsimp only [τ, φ]
        simp only [hodd, ↓reduceIte, Equiv.coe_fn_mk, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        have hk_le : k.val ≤ d - 1 := by omega
        have hsub : Complex.I * ((2 * ((d - 1 - k.val : ℕ) : ℂ) + 1) * Real.pi / (d : ℂ)) =
            -Complex.I * ((2 * (k.val : ℂ) + 1) * Real.pi / (d : ℂ)) + 2 * Real.pi * Complex.I := by
          rw [Nat.cast_sub hk_le, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          field_simp [hdne]; ring
        rw [hsub, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have havg : (∑ k : Fin d,
        let z := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
        z / (‖z‖ : ℂ)) =
        ∑ k : Fin d, ((|Real.cos (φ k / 2)| : ℝ) : ℂ) := by
      have h2sum : (2 : ℂ) * (∑ k : Fin d,
          let z := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
          z / (‖z‖ : ℂ)) =
          ∑ k : Fin d, (2 : ℂ) * ((|Real.cos (φ k / 2)| : ℝ) : ℂ) := by
        have hτsum : (∑ k : Fin d,
            let z := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
            z / (‖z‖ : ℂ)) =
            ∑ k : Fin d,
              let z := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
              star z / (‖z‖ : ℂ) := by
          rw [← Equiv.sum_comp τ]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [hτ_exp k]
          have hst : (1 : ℂ) + star (Complex.exp (Complex.I * (φ k : ℂ))) =
              star ((1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))) := by
            simp [star_add]
          rw [hst, Complex.star_def, Complex.norm_conj]
        have htwo : (2 : ℂ) * (∑ k : Fin d,
            let z := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
            z / (‖z‖ : ℂ)) =
            (∑ k : Fin d,
              let z := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
              z / (‖z‖ : ℂ)) +
            (∑ k : Fin d,
              let z := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
              star z / (‖z‖ : ℂ)) := by
          rw [← hτsum]; ring
        rw [htwo, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only
        let z : ℂ := (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ))
        have hz_ne : z ≠ 0 := by
          have := hphase_ne k ⟨0, by omega⟩
          simpa [z] using this
        have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        have hzn_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzn_pos)
        have hnorm_z : ‖z‖ = 2 * |Real.cos (φ k / 2)| := by
          dsimp only [z]
          have h1 : (1 : ℂ) + Complex.exp (Complex.I * (φ k : ℂ)) =
              Complex.exp (Complex.I * ((φ k / 2 : ℝ) : ℂ)) *
                (Complex.exp (Complex.I * ((-(φ k / 2) : ℝ) : ℂ)) + Complex.exp (Complex.I * ((φ k / 2 : ℝ) : ℂ))) := by
            rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
            have ha : Complex.I * ((φ k / 2 : ℝ) : ℂ) + Complex.I * ((-(φ k / 2) : ℝ) : ℂ) = 0 := by
              push_cast; ring
            have hb : Complex.I * ((φ k / 2 : ℝ) : ℂ) + Complex.I * ((φ k / 2 : ℝ) : ℂ) = Complex.I * (φ k : ℂ) := by
              push_cast; ring
            rw [ha, hb, Complex.exp_zero]
          have h2 : Complex.exp (Complex.I * ((-(φ k / 2) : ℝ) : ℂ)) + Complex.exp (Complex.I * ((φ k / 2 : ℝ) : ℂ)) =
              ((2 * Real.cos (φ k / 2) : ℝ) : ℂ) := by
            rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I]
            simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
              Complex.ofReal_ofNat, Complex.ofReal_cos]
            ring
          rw [h1, h2, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hre_z : z + star z = ((4 * Real.cos (φ k / 2) ^ 2 : ℝ) : ℂ) := by
          dsimp only [z]
          rw [Complex.star_def, map_add, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal, mul_comm Complex.I, mul_comm (-Complex.I), mul_neg, ← neg_mul,
            Complex.exp_mul_I, Complex.exp_mul_I]
          simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
          have hcos2 : 2 + 2 * Real.cos (φ k) = 4 * Real.cos (φ k / 2) ^ 2 := by
            have := Real.cos_two_mul (φ k / 2)
            have h2m : 2 * (φ k / 2) = φ k := by ring
            rw [h2m] at this; linarith
          have hL : (1 : ℂ) + (Complex.cos (φ k) + Complex.sin (φ k) * Complex.I) +
              (1 + (Complex.cos (φ k) + -Complex.sin (φ k) * Complex.I)) =
              (((2 + 2 * Real.cos (φ k) : ℝ) : ℂ)) := by
            simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
            ring
          rw [hL, hcos2]
        rw [← add_div, hre_z, hnorm_z]
        have habs_ne : ((|Real.cos (φ k / 2)| : ℝ) : ℂ) ≠ 0 := by
          rw [hnorm_z] at hzn_pos
          exact Complex.ofReal_ne_zero.mpr (by linarith)
        have hsq_abs : (Real.cos (φ k / 2) ^ 2 : ℝ) = |Real.cos (φ k / 2)| ^ 2 := (sq_abs _).symm
        rw [hsq_abs]
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
        field_simp [habs_ne]; norm_num
      rw [← Finset.mul_sum] at h2sum
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2sum
    rw [havg, ← Complex.ofReal_sum]
    congr 1
    -- Step 3: Exact telescoping sum ∑_k |cos(φ k / 2)| = 1 / sin(π / (2d))
    let δ : ℝ := Real.pi / (d : ℝ)
    have hδ_pos : 0 < δ := div_pos Real.pi_pos hd_pos
    have hδ2 : δ / 2 = Real.pi / (2 * (d : ℝ)) := by dsimp only [δ]; ring
    have htel : ∀ θ : ℝ,
        2 * Real.sin (δ / 2) * ∑ j : Fin d, Real.cos (θ + (j.val : ℝ) * δ) =
        -2 * Real.sin (θ - δ / 2) := by
      intro θ
      rw [Finset.mul_sum]
      have hstep : ∀ j : Fin d,
          2 * Real.sin (δ / 2) * Real.cos (θ + (j.val : ℝ) * δ) =
          Real.sin (θ + ((j.val + 1 : ℕ) : ℝ) * δ - δ / 2) - Real.sin (θ + (j.val : ℝ) * δ - δ / 2) := by
        intro j
        have h1 : θ + ((j.val + 1 : ℕ) : ℝ) * δ - δ / 2 = (θ + (j.val : ℝ) * δ) + δ / 2 := by
          push_cast; ring
        have h2 : θ + (j.val : ℝ) * δ - δ / 2 = (θ + (j.val : ℝ) * δ) - δ / 2 := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      simp_rw [hstep]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        Real.sin (θ + ((j + 1 : ℕ) : ℝ) * δ - δ / 2) - Real.sin (θ + (j : ℝ) * δ - δ / 2))]
      rw [Finset.sum_range_sub (fun j : ℕ => Real.sin (θ + (j : ℝ) * δ - δ / 2)) d]
      have hdδ : (d : ℝ) * δ = Real.pi := mul_div_cancel₀ _ (ne_of_gt hd_pos)
      have harg : θ + (d : ℝ) * δ - δ / 2 = (θ - δ / 2) + Real.pi := by linarith
      rw [harg, Real.sin_add_pi, Nat.cast_zero, zero_mul, add_zero]; ring
    have hmul_s : 2 * s * ∑ k : Fin d, |Real.cos (φ k / 2)| = 2 := by
      have hshift_sum : ∃ θ : ℝ,
          θ - δ / 2 = -Real.pi / 2 ∧
          (∑ k : Fin d, |Real.cos (φ k / 2)|) = ∑ j : Fin d, Real.cos (θ + (j.val : ℝ) * δ) := by
        let θ : ℝ := -Real.pi / 2 + δ / 2
        refine ⟨θ, by dsimp only [θ]; ring, ?_⟩
        let m : ℕ := d / 2
        let ρ : Fin d ≃ Fin d := finAddEquiv d (by omega) m (by dsimp only [m]; omega)
        rw [← Equiv.sum_comp ρ (fun j => Real.cos (θ + (j.val : ℝ) * δ))]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcos_nn : 0 ≤ Real.cos (θ + ((ρ k).val : ℝ) * δ) := by
          apply Real.cos_nonneg_of_mem_Icc
          constructor
          · dsimp only [θ]
            have : (0 : ℝ) ≤ ((ρ k).val : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hδ_pos)
            linarith
          · dsimp only [θ]
            have hle : ((ρ k).val : ℝ) ≤ (d : ℝ) - 1 := by
              have : (ρ k).val + 1 ≤ d := (ρ k).isLt
              have : ((ρ k).val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
              linarith
            have hdδ : (d : ℝ) * δ = Real.pi := mul_div_cancel₀ _ (ne_of_gt hd_pos)
            nlinarith
        have habs_add_pi : ∀ (x : ℝ) (q : ℤ), |Real.cos (x + (q : ℝ) * Real.pi)| = |Real.cos x| := by
          intro x q
          rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
        rw [← abs_of_nonneg hcos_nn]
        have hdiv : k.val + m = d * ((k.val + m) / d) + (k.val + m) % d := (Nat.div_add_mod _ _).symm
        have hdivR : (k.val : ℝ) + (m : ℝ) = (d : ℝ) * (((k.val + m) / d : ℕ) : ℝ) + (((k.val + m) % d : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        have harg : φ k / 2 = (θ + ((ρ k).val : ℝ) * δ) + ((((k.val + m) / d : ℕ) : ℤ) : ℝ) * Real.pi := by
          have hρval : ((ρ k).val : ℝ) = (((k.val + m) % d : ℕ) : ℝ) := rfl
          rw [hρval, Int.cast_natCast]
          dsimp only [φ, θ, δ]
          by_cases hodd : d % 2 = 1
          · simp only [hodd, ↓reduceIte]
            have hm : (2 * (m : ℝ) + 1) = (d : ℝ) := by
              have : 2 * m + 1 = d := by dsimp only [m]; omega
              exact_mod_cast this
            field_simp [ne_of_gt hd_pos]; nlinarith
          · simp only [hodd, ↓reduceIte]
            have hm : 2 * (m : ℝ) = (d : ℝ) := by
              have : 2 * m = d := by dsimp only [m]; omega
              exact_mod_cast this
            field_simp [ne_of_gt hd_pos]; nlinarith
        rw [harg, habs_add_pi]
      rcases hshift_sum with ⟨θ, hθ, hsum_eq⟩
      rw [hsum_eq]
      have ht := htel θ
      rw [hθ, hδ2, neg_div, Real.sin_neg, Real.sin_pi_div_two] at ht
      dsimp only [s]; linarith
    have hsne : s ≠ 0 := ne_of_gt hsin_pos
    apply mul_left_cancel₀ (show 2 * s ≠ 0 by positivity)
    rw [hmul_s]; field_simp [hsne]
  -- Assemble all 4 conclusions of czd_exact_product_decomp
  refine ⟨c, V, W, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨diag_isUnitary _ (fun a => ?_), diag_isUnitary _ (fun b => ?_)⟩
    · fin_cases a
      · simp
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.star_def]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        simp [Complex.conj_I, Complex.conj_ofReal]
    · exact div_norm_unit _ (hphase_ne k b)
  · ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [czGate, diagUnitary, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      kron, Matrix.of_apply, smul_eq_mul, c, V, W]
    by_cases hEq : (a, b) = (a', b')
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      rw [← Finset.mul_sum]
      fin_cases a
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_mul]
        rw [hsum_W b]
        have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsin_pos)
        push_cast; exact (mul_inv_cancel₀ hsne).symm
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        have hterm : ∀ k : Fin d,
            Complex.exp (-Complex.I * (φ k : ℂ)) *
              (((1 : ℂ) + Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ)))) /
               ‖(1 : ℂ) + Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ)))‖) =
            Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / (d : ℂ)) *
              star (((1 : ℂ) + Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ)))) /
               ‖(1 : ℂ) + Complex.exp (Complex.I * ((φ k : ℂ) + 2 * Real.pi * (b.val : ℂ) / (d : ℂ)))‖) := by
          intro k
          have h := exp_neg_mul_phase_div_norm (φ k) (2 * Real.pi * (b.val : ℝ) / (d : ℝ))
          have hpsi : ((2 * Real.pi * (b.val : ℝ) / (d : ℝ) : ℝ) : ℂ) = 2 * Real.pi * (b.val : ℂ) / (d : ℂ) := by
            push_cast; rfl
          have hIpsi : Complex.I * (2 * Real.pi * (b.val : ℂ) / (d : ℂ)) =
              2 * Real.pi * Complex.I * (b.val : ℂ) / (d : ℂ) := by ring
          simpa only [hpsi, hIpsi] using h
        simp_rw [hterm, ← Finset.mul_sum, ← star_sum, hsum_W b, Complex.star_def, Complex.conj_ofReal]
        have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsin_pos)
        push_cast; field_simp [hsne]
    · simp only [hEq, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases ha : a = a'
      · have hb : b ≠ b' := fun hb => hEq (Prod.ext ha hb)
        simp [hb]
      · simp [ha]
  · simp only [c, s, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsin_pos), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · simp only [c, s, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsin_pos), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- **Theorem 4(d) (Exact product-unitary `ℓ₁` norm):** For every `d ≥ 2`,
    `ν₁(CZ_d) = d sin(π / (2d))`. -/
theorem thm_czd_nu1_exact {d : ℕ} (hd : 2 ≤ d) :
    nu1 (czGate d) = (d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hv_ge : Real.sqrt 2 ≤ (d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))) := czd_d_sin_ge_sqrt2 hd
  have hv_pos : 0 < (d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hv_ge
  rcases czd_exact_product_decomp hd with ⟨c0, V0, W0, hVW0, hdec0, hl1_0, _⟩
  apply le_antisymm
  · refine csInf_le ?_ ⟨d, c0, V0, W0, hVW0, hdec0, hl1_0.symm⟩
    exact ⟨0, by rintro _ ⟨k, c, V, W, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _⟩
  · refine le_csInf ⟨_, ⟨d, c0, V0, W0, hVW0, hdec0, hl1_0.symm⟩⟩ ?_
    rintro t ⟨k, c, V, W, hVW, hdecomp, rfl⟩
    have hU : IsUnitary (czGate d) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      by_cases hEq : (a, b) = (a', b')
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp only [czGate, diagUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.one_apply_eq]
        rw [Finset.sum_eq_single (a, b)]
        · simp only [↓reduceIte]
          by_cases ha : a = 0
          · simp [ha]
          · simp only [ha, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
            have h0 : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (b.val : ℂ) / (d : ℂ)) +
                2 * Real.pi * Complex.I * (b.val : ℂ) / (d : ℂ) = 0 := by
              simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
                Complex.conj_natCast]
              ring
            rw [h0, Complex.exp_zero]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [czGate, diagUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.one_apply_ne hEq]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = (a, b)
        · subst hx; simp [hEq]
        · simp [hx]
    have h1 : (1 : ℝ) ≤ (∑ j : Fin k, ‖c j‖) * ((d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (Fin 2 × Fin d) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hUU : hsInner (czGate d) (czGate d) = 1 := by
        unfold IsUnitary at hU
        dsimp only [hsInner]; rw [hU, Matrix.trace_one]
        have hne : ((Fintype.card (Fin 2 × Fin d) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt hcard_pos)
        push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hne)
      have hU1 : ‖hsInner (czGate d) (czGate d)‖ = 1 := by rw [hUU, norm_one]
      have hUeq : hsInner (czGate d) (czGate d) =
          ∑ j : Fin k, c j * hsInner (czGate d) (kron (V j) (W j)) := by
        conv_lhs => rhs; rw [hdecomp]
        simp only [hsInner, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [← hU1, hUeq]
      calc ‖∑ j : Fin k, c j * hsInner (czGate d) (kron (V j) (W j))‖
          ≤ ∑ j : Fin k, ‖c j * hsInner (czGate d) (kron (V j) (W j))‖ := norm_sum_le _ _
        _ = ∑ j : Fin k, ‖c j‖ * ‖hsInner (czGate d) (kron (V j) (W j))‖ :=
            Finset.sum_congr rfl fun j _ => norm_mul _ _
        _ ≤ ∑ j : Fin k, ‖c j‖ * ((d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (thm_czd_overlap_bound hd (V j) (W j) (hVW j).1 (hVW j).2) (norm_nonneg _)
        _ = (∑ j : Fin k, ‖c j‖) * ((d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))))⁻¹ := by
            rw [← Finset.sum_mul]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hv_pos)
    rwa [one_mul, inv_mul_cancel_right₀ (ne_of_gt hv_pos)] at hmul

/-- **Theorem 4(d) (Product-extent bounds for all `d ≥ 2`):**
    `(3/2) d² sin²(π / (2d)) ≤ ξ_HL(CZ_d) ≤ (2d² - d) sin²(π / (2d))`. -/
theorem thm_czd_extent_bounds {d : ℕ} (hd : 2 ≤ d) :
    (3 / 2 : ℝ) * ((d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ)))) ^ 2 ≤ xiHL (czGate d) ∧
    xiHL (czGate d) ≤ (2 * (d : ℝ) ^ 2 - (d : ℝ)) * Real.sin (Real.pi / (2 * (d : ℝ))) ^ 2 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hU : IsUnitary (czGate d) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    by_cases hEq : (a, b) = (a', b')
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp only [czGate, diagUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (a, b)]
      · simp only [↓reduceIte]
        by_cases ha : a = 0
        · simp [ha]
        · simp only [ha, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          have h0 : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (b.val : ℂ) / (d : ℂ)) +
              2 * Real.pi * Complex.I * (b.val : ℂ) / (d : ℂ) = 0 := by
            simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
              Complex.conj_natCast]
            ring
          rw [h0, Complex.exp_zero]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [czGate, diagUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Matrix.one_apply_ne hEq]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x = (a, b)
      · subst hx; simp [hEq]
      · simp [hx]
  rcases czd_exact_product_decomp hd with ⟨c0, V0, W0, hVW0, hdec0, _, hxi0⟩
  have hlb_mem : ∀ y ∈ {t : ℝ | ∃ (k : ℕ) (c : Fin k → ℂ)
      (V : Fin k → Matrix (Fin 2) (Fin 2) ℂ) (W : Fin k → Matrix (Fin d) (Fin d) ℂ),
      (∀ j, IsUnitary (V j) ∧ IsUnitary (W j)) ∧
      czGate d = ∑ j, c j • kron (V j) (W j) ∧
      t = 2 * (∑ j, ‖c j‖) ^ 2 - ∑ j, ‖c j‖ ^ 2},
      (3 / 2 : ℝ) * ((d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ)))) ^ 2 ≤ y := by
    rintro y ⟨k, c, V, W, hVW, hdecomp, rfl⟩
    exact thm_product_extent_lb_of_overlap (czGate d) hU
      ((d : ℝ) * Real.sin (Real.pi / (2 * (d : ℝ))))
      (czd_d_sin_ge_sqrt2 hd)
      (fun V' W' hV' hW' => thm_czd_overlap_bound hd V' W' hV' hW')
      c V W hVW hdecomp
  refine ⟨?_, ?_⟩
  · exact le_csInf ⟨_, ⟨d, c0, V0, W0, hVW0, hdec0, hxi0.symm⟩⟩ hlb_mem
  · exact csInf_le ⟨_, hlb_mem⟩ ⟨d, c0, V0, W0, hVW0, hdec0, hxi0.symm⟩

/-- **Theorem 4(d) (`d = 2` exact value):** `ξ_HL(CZ_2) = 3`. -/
theorem thm_cz2_xiHL_exact : xiHL (czGate 2) = 3 := by
  have h := thm_czd_extent_bounds (d := 2) le_rfl
  have hsin : Real.sin (Real.pi / (2 * ((2 : ℕ) : ℝ))) = Real.sqrt 2 / 2 := by
    have : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by push_cast; ring
    rw [this, Real.sin_pi_div_four]
  rw [hsin] at h
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have h1 : (3 / 2 : ℝ) * (((2 : ℕ) : ℝ) * (Real.sqrt 2 / 2)) ^ 2 = 3 := by
    push_cast; nlinarith [Real.sq_sqrt zero_le_two]
  have h2 : (2 * ((2 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ)) * (Real.sqrt 2 / 2) ^ 2 = 3 := by
    rw [hsq]; push_cast; norm_num
  linarith [h.1, h.2]

/-- **Theorem 3 & Theorem 4(d) (Product-extent separation for all `d ≥ 3`):**
    `27/8 ≤ ξ_HL(CZ_d)` for every `d ≥ 3`, and at `d = 3`, `γ_LO(CZ_3) = 25/8 < 27/8 ≤ ξ_HL(CZ_3) ≤ 15/4`. -/
theorem thm_czd_extent_ge_27_8 {d : ℕ} (hd : 3 ≤ d) : (27 / 8 : ℝ) ≤ xiHL (czGate d) := by
  have h1 := (thm_czd_extent_bounds (by omega : 2 ≤ d)).1
  have h2 := czd_d_sin_ge_three_halves hd
  nlinarith

theorem thm_cz3_product_extent_separation :
    gammaLO (czGate 3) = 25 / 8 ∧
    (25 / 8 : ℝ) < 27 / 8 ∧
    (27 / 8 : ℝ) ≤ xiHL (czGate 3) ∧
    xiHL (czGate 3) ≤ 15 / 4 := by
  have hb := thm_czd_extent_bounds (d := 3) (by norm_num)
  have hsin : Real.sin (Real.pi / (2 * ((3 : ℕ) : ℝ))) = 1 / 2 := by
    have : Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 := by push_cast; ring
    rw [this, Real.sin_pi_div_six]
  rw [hsin] at hb
  refine ⟨thm_cz3_exact_gammaLO, by norm_num, thm_czd_extent_ge_27_8 le_rfl, ?_⟩
  have h15 : (2 * ((3 : ℕ) : ℝ) ^ 2 - ((3 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ 2 = 15 / 4 := by
    push_cast; norm_num
  linarith [hb.2]

/-- Asymptotic limit constant: `3 π² / 8 ≥ 3.701101`. -/
lemma czd_extent_asymptotic_const_ge : (3.701101 : ℝ) ≤ 3 * Real.pi ^ 2 / 8 := by
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  nlinarith

end Theorem4d

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
