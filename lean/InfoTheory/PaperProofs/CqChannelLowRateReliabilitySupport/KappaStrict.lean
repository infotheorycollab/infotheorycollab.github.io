import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KappaProps

/-!
# Proposition 2 and Corollary 1: `κ_bin = 1` exactly for dominated commuting pairs

* `kappa_third_eq_one_iff`: `κ_{1/3} = 1` iff `ρ_x ρ_{x̄} = z² ρ_x²` for some letter `x`.
* `kbin_eq_one_iff`: the same condition is equivalent to `κ_bin = 1`.
* `commute_of_dominated`: under this condition `ρ_0` and `ρ_1` commute.
* `kbin_lt_one`: hence `κ_bin ≤ κ_{1/3} < 1` for every noncommuting pair.
* `noncommuting_reduction` (given Holevo (2000), eq. (7)): for every noncommuting pair,
  `(1 - κ_bin) a > 0` and `E_± = F_±` on `(0, (1 - κ_bin) a]`.

The equality case is read off from the pointwise identity
`α³ (ζα - β)² (ζα + 2β) = ζ³ α⁶ - 3 ζ α⁴ β² + 2 α³ β³` with `α = p^{1/6}`, `β = q^{1/6}`,
`ζ = z^{1/3}`, summed against `|⟨e_{xr}|e_{x̄s}⟩|²`.  No full-rank assumption is used.
-/

open scoped BigOperators Matrix

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {d : ℕ} (W : CQChannel Bool d)

/-- One output is dominated by the other: `ρ_x ρ_{x̄} = z² ρ_x²` for some letter `x`. -/
def IsDominated : Prop :=
  ∃ x, W.ρ x * W.ρ (!x) = ((zB W : ℂ) ^ 2) • (W.ρ x * W.ρ x)

lemma pw_sixth {p : ℝ} (hp : 0 ≤ p) {s : ℝ} {k : ℕ} (hk : k ≠ 0) (hs : s = k / 6) :
    pw p s = (p ^ (1 / 6 : ℝ)) ^ k := by
  unfold pw
  split_ifs with h
  · rw [h, Real.zero_rpow (by norm_num), zero_pow hk]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hp, hs]; congr 1; ring

lemma affinity_not (x : Bool) : affinity W x (!x) = zB W := by
  rw [affinity_bool]; cases x <;> simp

/-- Equality case of `f_x(1/3) ≤ z^{2/3}`: whenever two eigenvectors overlap and the eigenvalue of
`ρ_x` is nonzero, the eigenvalues are in the fixed ratio `z²`. -/
lemma ratio_of_extremal (hz0 : 0 < zB W) (x : Bool)
    (h : mom W x (1 / 3) = zB W ^ (2 / 3 : ℝ)) (r s : Fin d) :
    eLam W x r = 0 ∨ ov W x (!x) r s = 0 ∨ eLam W (!x) s = zB W ^ 2 * eLam W x r := by
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = zB W ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζdef]; positivity
  have hζ3 : ζ ^ 3 = zB W := by
    rw [hζdef, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  have hζ2 : zB W ^ (2 / 3 : ℝ) = ζ ^ 2 := by
    rw [hζdef, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  obtain ⟨α, hα⟩ : ∃ α : Fin d → ℝ, ∀ r, α r = eLam W x r ^ (1 / 6 : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℝ, ∀ s, β s = eLam W (!x) s ^ (1 / 6 : ℝ) := ⟨_, fun _ => rfl⟩
  have hα0 : ∀ r, 0 ≤ α r := fun r => by rw [hα]; exact Real.rpow_nonneg (eLam_nonneg W _ _) _
  have hβ0 : ∀ s, 0 ≤ β s := fun s => by rw [hβ]; exact Real.rpow_nonneg (eLam_nonneg W _ _) _
  have hα6 : ∀ r, α r ^ 6 = eLam W x r := fun r => by
    rw [hα, ← pw_sixth (eLam_nonneg W _ _) (s := 1) (by norm_num) (by norm_num), pw_one]
  have hβ6 : ∀ s, β s ^ 6 = eLam W (!x) s := fun s => by
    rw [hβ, ← pw_sixth (eLam_nonneg W _ _) (s := 1) (by norm_num) (by norm_num), pw_one]
  have e1 : ∑ r, ∑ s, α r ^ 6 * ‖ov W x (!x) r s‖ ^ 2 = 1 := by
    simp only [← Finset.mul_sum, sum_norm_ov_sq, mul_one, hα6, sum_eLam]
  have e2 : ∑ r, ∑ s, α r ^ 4 * β s ^ 2 * ‖ov W x (!x) r s‖ ^ 2 = ζ ^ 2 := by
    rw [← hζ2, ← h, mom_eq]; unfold momC
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [pw_sixth (eLam_nonneg W _ _) (k := 4) (by norm_num) (by norm_num),
      pw_sixth (eLam_nonneg W _ _) (k := 2) (by norm_num) (by norm_num), hα, hβ]
  have e3 : ∑ r, ∑ s, α r ^ 3 * β s ^ 3 * ‖ov W x (!x) r s‖ ^ 2 = ζ ^ 3 := by
    rw [hζ3, ← affinity_not W x, ← momC_half]; unfold momC
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [pw_sixth (eLam_nonneg W _ _) (k := 3) (by norm_num) (by norm_num),
      pw_sixth (eLam_nonneg W _ _) (k := 3) (by norm_num) (by norm_num), hα, hβ]
  have hD0 : ∀ r s, 0 ≤ α r ^ 3 * (ζ * α r - β s) ^ 2 * (ζ * α r + 2 * β s) *
      ‖ov W x (!x) r s‖ ^ 2 := fun r s =>
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hα0 r) 3) (sq_nonneg _))
      (add_nonneg (mul_nonneg hζ.le (hα0 r)) (mul_nonneg zero_le_two (hβ0 s)))) (sq_nonneg _)
  have hsum : ∑ r, ∑ s, α r ^ 3 * (ζ * α r - β s) ^ 2 * (ζ * α r + 2 * β s) *
      ‖ov W x (!x) r s‖ ^ 2 = 0 := by
    calc _ = ζ ^ 3 * (∑ r, ∑ s, α r ^ 6 * ‖ov W x (!x) r s‖ ^ 2)
          - 3 * ζ * (∑ r, ∑ s, α r ^ 4 * β s ^ 2 * ‖ov W x (!x) r s‖ ^ 2)
          + 2 * (∑ r, ∑ s, α r ^ 3 * β s ^ 3 * ‖ov W x (!x) r s‖ ^ 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            ring
      _ = 0 := by rw [e1, e2, e3]; ring
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
    Finset.sum_nonneg fun s _ => hD0 r s).mp hsum r (Finset.mem_univ r)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hD0 r s).mp h1 s (Finset.mem_univ s)
  by_cases ha : α r = 0
  · left; rw [← hα6, ha]; norm_num
  by_cases ho : ov W x (!x) r s = 0
  · exact Or.inr (Or.inl ho)
  refine Or.inr (Or.inr ?_)
  have hapos : 0 < α r := lt_of_le_of_ne (hα0 r) (Ne.symm ha)
  have hn : 0 < ‖ov W x (!x) r s‖ ^ 2 := by positivity
  have h3 : 0 < ζ * α r + 2 * β s := by have := hβ0 s; positivity
  have h4 : (ζ * α r - β s) ^ 2 = 0 := by
    rcases mul_eq_zero.mp h2 with h5 | h5
    · rcases mul_eq_zero.mp h5 with h6 | h6
      · rcases mul_eq_zero.mp h6 with h7 | h7
        · exact absurd h7 (pow_pos hapos 3).ne'
        · exact h7
      · exact absurd h6 h3.ne'
    · exact absurd h5 hn.ne'
  have h5 : β s = ζ * α r := by have := pow_eq_zero_iff (two_ne_zero) |>.mp h4; linarith
  rw [← hα6, ← hβ6, h5, ← hζ3]; ring

/-- The matrix identity `ρ_x ρ_{x̄} = z² ρ_x²` in the two eigenbases. -/
lemma dominated_iff_ratio (x : Bool) (c : ℝ) :
    W.ρ x * W.ρ (!x) = (c : ℂ) • (W.ρ x * W.ρ x) ↔
      ∀ r s, eLam W x r = 0 ∨ ov W x (!x) r s = 0 ∨ eLam W (!x) s = c * eLam W x r := by
  set Dp := Matrix.diagonal (fun a => (eLam W x a : ℂ))
  set Dq := Matrix.diagonal (fun a => (eLam W (!x) a : ℂ))
  set O := ov W x (!x) with hO
  have hUU : (eU W x)ᴴ = O * (eU W (!x))ᴴ := by
    rw [hO, ov, Matrix.mul_assoc, eU_mul_star, Matrix.mul_one]
  have hL : W.ρ x * W.ρ (!x) = eU W x * (Dp * O * Dq) * (eU W (!x))ᴴ := by
    rw [rho_eq W x, rho_eq W (!x), hO, ov]; simp only [Matrix.mul_assoc]; rfl
  have hR : W.ρ x * W.ρ x = eU W x * (Dp * Dp * O) * (eU W (!x))ᴴ := by
    conv_lhs => rw [rho_eq W x]
    rw [conj_diag_mul]
    conv_lhs => rw [hUU]
    have : Matrix.diagonal ((fun a => (eLam W x a : ℂ)) * fun a => (eLam W x a : ℂ)) = Dp * Dp := by
      rw [Matrix.diagonal_mul_diagonal]; rfl
    rw [this]; simp only [Matrix.mul_assoc]
  have hinj : ∀ M N : Matrix (Fin d) (Fin d) ℂ,
      eU W x * M * (eU W (!x))ᴴ = eU W x * N * (eU W (!x))ᴴ → M = N := by
    intro M N h
    have h' := congrArg (fun A => (eU W x)ᴴ * A * eU W (!x)) h
    simp only [Matrix.mul_assoc] at h'
    rw [eU_star_mul, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      eU_star_mul, Matrix.one_mul, Matrix.one_mul] at h'
    exact h'
  have hent : ∀ r s, (Dp * O * Dq) r s = ((eLam W x r * eLam W (!x) s : ℝ) : ℂ) * O r s := by
    intro r s
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; push_cast; ring
  have hent2 : ∀ r s, ((c : ℂ) • (Dp * Dp * O)) r s =
      ((c * eLam W x r * eLam W x r : ℝ) : ℂ) * O r s := by
    intro r s
    rw [Matrix.smul_apply, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.diagonal_mul,
      smul_eq_mul]
    push_cast; ring
  rw [hL, hR]
  have hsm : (c : ℂ) • (eU W x * (Dp * Dp * O) * (eU W (!x))ᴴ) =
      eU W x * ((c : ℂ) • (Dp * Dp * O)) * (eU W (!x))ᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsm]
  constructor
  · intro h r s
    have h1 := congrFun (congrFun (hinj _ _ h) r) s
    rw [hent, hent2] at h1
    by_cases ho : O r s = 0
    · exact Or.inr (Or.inl ho)
    have h2 : eLam W x r * eLam W (!x) s = c * eLam W x r * eLam W x r := by
      exact_mod_cast mul_right_cancel₀ ho h1
    by_cases hp : eLam W x r = 0
    · exact Or.inl hp
    refine Or.inr (Or.inr (mul_left_cancel₀ hp ?_))
    rw [h2]; ring
  · intro h
    congr 2
    ext r s
    rw [hent, hent2]
    rcases h r s with h1 | h1 | h1
    · rw [h1]; simp
    · rw [show O r s = 0 from h1]; simp
    · rw [h1]; congr 2; ring

/-- For a dominated pair the moments are pure exponentials: `f_x(s) = z^{2s}`. -/
lemma mom_of_ratio (hz0 : 0 < zB W) (x : Bool)
    (h : ∀ r s, eLam W x r = 0 ∨ ov W x (!x) r s = 0 ∨
      eLam W (!x) s = zB W ^ 2 * eLam W x r) (t : ℝ) :
    mom W x t = zB W ^ (2 * t) := by
  rw [mom_eq]; unfold momC
  have hterm : ∀ r s, pw (eLam W x r) (1 - t) * pw (eLam W (!x) s) t * ‖ov W x (!x) r s‖ ^ 2 =
      zB W ^ (2 * t) * (eLam W x r * ‖ov W x (!x) r s‖ ^ 2) := by
    intro r s
    rcases h r s with h1 | h1 | h1
    · rw [h1, pw_zero_left]; ring
    · rw [h1]; simp
    · by_cases hp : eLam W x r = 0
      · rw [hp, pw_zero_left]; ring
      · have hz2 : (0 : ℝ) < zB W ^ 2 := by positivity
        have h2 : pw (zB W ^ 2) t = zB W ^ (2 * t) := by
          unfold pw
          rw [if_neg hz2.ne', ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
        rw [h1, pw_mul hz2.le (eLam_nonneg W _ _), h2]
        calc _ = zB W ^ (2 * t) * (pw (eLam W x r) (1 - t) * pw (eLam W x r) t) *
              ‖ov W x (!x) r s‖ ^ 2 := by ring
          _ = _ := by rw [pw_mul_pw (eLam_nonneg W _ _), sub_add_cancel, pw_one]; ring
  simp only [hterm, ← Finset.mul_sum, sum_norm_ov_sq, mul_one, sum_eLam]

/-- For a dominated pair, `κ_u ≥ 1` for every `u`. -/
lemma one_le_kappaU (hz0 : 0 < zB W) (hz1 : zB W < 1) (hdom : IsDominated W) (u : ℝ) :
    1 ≤ kappaU W u := by
  obtain ⟨x, hx⟩ := hdom
  have hx' : W.ρ x * W.ρ (!x) = ((zB W ^ 2 : ℝ) : ℂ) • (W.ρ x * W.ρ x) := by
    rw [hx]; push_cast; rfl
  have hr := (dominated_iff_ratio W x _).mp hx'
  have hd := d0B_pos W hz0 hz1
  have hmx := mom_of_ratio W hz0 x hr
  have hswap : mom W (!x) (2 * u) = mom W x (1 - 2 * u) := by
    rw [mom_eq, mom_eq, Bool.not_not, ← momC_swap W x (!x)]
    congr 1; ring
  have hM : zB W ^ (2 * (1 - 2 * u)) ≤ Mu W u := by
    rw [← hmx, ← hswap]; unfold Mu
    cases x
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hN : zB W ^ (2 * u) ≤ Nu W u := by
    rw [← hmx]; unfold Nu
    cases x
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM' := Real.log_le_log (Real.rpow_pos_of_pos hz0 _) hM
  have hN' := Real.log_le_log (Real.rpow_pos_of_pos hz0 _) hN
  rw [Real.log_rpow hz0] at hM' hN'
  refine le_trans ?_ (le_max_right _ _)
  have : -1 ≤ (Real.log (Mu W u) / 2 + Real.log (Nu W u)) / d0B W := by
    rw [le_div_iff₀ hd]
    have : Real.log (zB W) = -d0B W := by unfold d0B; ring
    rw [this] at hM' hN'
    linarith
  linarith

/-- **Proposition 2**, first equivalence: `κ_{1/3} = 1` iff `ρ_x ρ_{x̄} = z² ρ_x²` for some `x`. -/
theorem kappa_third_eq_one_iff (hz0 : 0 < zB W) (hz1 : zB W < 1) :
    kappaU W (1 / 3) = 1 ↔ IsDominated W := by
  obtain ⟨hMN, hN, hlo, hhi, hk, -, hk1, -, -⟩ := prop1b W hz0 hz1
  have hd := d0B_pos W hz0 hz1
  refine ⟨fun h => ?_, fun h => le_antisymm hk1 (one_le_kappaU W hz0 hz1 h _)⟩
  have hMpos : 0 < Mu W (1 / 3) := lt_of_lt_of_le hz0 hlo
  have hlog : Real.log (Mu W (1 / 3)) = Real.log (zB W ^ (2 / 3 : ℝ)) := by
    rw [Real.log_rpow hz0]
    have h1 : 3 * Real.log (Mu W (1 / 3)) / (2 * d0B W) = -1 := by linarith
    rw [div_eq_iff (by positivity)] at h1
    have : Real.log (zB W) = -d0B W := by unfold d0B; ring
    rw [this]; linarith
  have hMeq : max (mom W false (1 / 3)) (mom W true (1 / 3)) = zB W ^ (2 / 3 : ℝ) := by
    rw [← hN, ← hMN]
    exact Real.log_injOn_pos hMpos (Real.rpow_pos_of_pos hz0 _) hlog
  obtain ⟨x, hx⟩ : ∃ x, mom W x (1 / 3) = zB W ^ (2 / 3 : ℝ) := by
    rcases max_choice (mom W false (1 / 3)) (mom W true (1 / 3)) with h1 | h1
    · exact ⟨false, by rw [← hMeq, h1]⟩
    · exact ⟨true, by rw [← hMeq, h1]⟩
  refine ⟨x, ?_⟩
  have := (dominated_iff_ratio W x (zB W ^ 2)).mpr (ratio_of_extremal W hz0 x hx)
  rw [this]; push_cast; rfl

/-- **Proposition 2**, second equivalence: `κ_bin = 1` iff `ρ_x ρ_{x̄} = z² ρ_x²` for some `x`. -/
theorem kbin_eq_one_iff (hz0 : 0 < zB W) (hz1 : zB W < 1) : kbin W = 1 ↔ IsDominated W := by
  obtain ⟨-, -, -, -, -, -, hk1, -, hkb⟩ := prop1b W hz0 hz1
  constructor
  · intro h
    refine (kappa_third_eq_one_iff W hz0 hz1).mp (le_antisymm hk1 ?_)
    exact h.symm.le.trans (kbin_le W hz0 hz1 (1 / 3) (by norm_num) (by norm_num))
  · intro h
    have : Nonempty (Set.Ioc (0 : ℝ) (1 / 2)) := ⟨⟨1 / 2, by norm_num, le_rfl⟩⟩
    exact le_antisymm hkb (le_ciInf fun u => one_le_kappaU W hz0 hz1 h u)

/-- A dominated pair commutes. -/
theorem commute_of_dominated (h : IsDominated W) : W.ρ false * W.ρ true = W.ρ true * W.ρ false := by
  obtain ⟨x, hx⟩ := h
  have hH : ∀ y, (W.ρ y)ᴴ = W.ρ y := fun y => (W.psd y).1
  have h1 := congrArg Matrix.conjTranspose hx
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hH, hH] at h1
  have h2 : star ((zB W : ℂ) ^ 2) = (zB W : ℂ) ^ 2 := by
    rw [star_pow]; exact congrArg (· ^ 2) (Complex.conj_ofReal _)
  rw [h2, ← hx] at h1
  cases x
  · exact h1.symm
  · exact h1

/-- **Proposition 2**, conclusion: `κ_bin ≤ κ_{1/3} < 1` for every noncommuting pair. -/
theorem kbin_lt_one (hz0 : 0 < zB W) (hz1 : zB W < 1)
    (hnc : W.ρ false * W.ρ true ≠ W.ρ true * W.ρ false) :
    kbin W ≤ kappaU W (1 / 3) ∧ kappaU W (1 / 3) < 1 := by
  obtain ⟨-, -, -, -, -, -, hk1, -, -⟩ := prop1b W hz0 hz1
  refine ⟨kbin_le W hz0 hz1 _ (by norm_num) (by norm_num), lt_of_le_of_ne hk1 fun h => hnc ?_⟩
  exact commute_of_dominated W ((kappa_third_eq_one_iff W hz0 hz1).mp h)

/-- **Corollary 1** (given Holevo (2000), eq. (7)): for noncommuting outputs, `E_± = F_±` on the
nonempty interval `(0, (1 - κ_bin) a]`. -/
theorem noncommuting_reduction (hz0 : 0 < zB W) (hz1 : zB W < 1)
    (hnc : W.ρ false * W.ρ true ≠ W.ρ true * W.ρ false) (hH : HolevoSRMBound) :
    0 < (1 - kbin W) * aB W ∧ ∀ R, 0 < R → R ≤ (1 - kbin W) * aB W →
      Eminus W R = Fminus W R ∧ Eplus W R = Fplus W R := by
  have h := kbin_lt_one W hz0 hz1 hnc
  exact ⟨mul_pos (by linarith [h.1, h.2]) (aB_pos W hz0 hz1),
    fun R hR hRa => binary_E_eq_F W hz0 hz1 hH hR hRa⟩

end InfoTheory.PaperProofs.CqChannelLowRateReliability
