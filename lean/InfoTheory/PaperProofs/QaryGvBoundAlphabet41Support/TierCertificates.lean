import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.TierObstruction
import Mathlib.Data.Fin.VecNotation

open Set

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The exact scalar evaluated by the rational interval certificate. -/
noncomputable def tierTangentValue {r : ℕ} (q : ℕ) (k : ℝ) (p : Fin r → ℝ)
    (d : ℝ) : ℝ :=
  tierThresholdMargin q k p d +
    (Real.log (((q : ℝ) - 1) * (1 - d) / d) - (tierDriftCoefficients q k p).2 * Real.log 49)^2 / 8

theorem tierThresholdMargin_sup_le {r : ℕ} {q : ℕ} (hq : 2 ≤ q)
    (k : ℝ) (p : Fin r → ℝ) {d limit : ℝ} (hd : d ∈ Ioo 0 1)
    (hlim : 0 < limit) (hlim₁ : limit ≤ 1) :
    sSup (tierThresholdMargin q k p '' Ioo 0 limit) ≤ tierTangentValue q k p d := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq₀ := (sub_pos.mpr hq').ne'
  have hd₀ := hd.1.ne'
  have hd₁ := (sub_pos.mpr hd.2).ne'
  have hderiv : deriv (Real.qaryEntropy q) d = Real.log (((q : ℝ) - 1) * (1 - d) / d) := by
    rw [Real.deriv_qaryEntropy hd₀ hd.2.ne, Real.log_div (mul_ne_zero hq₀ hd₁) hd₀,
      Real.log_mul hq₀ hd₁]
  apply csSup_le ((nonempty_Ioo.mpr hlim).image _)
  rintro _ ⟨δ, hδ, rfl⟩
  apply tierThresholdMargin_certified q k p hd ⟨hδ.1, hδ.2.trans_le hlim₁⟩
  rw [hderiv, tierTangentValue]

/-- The order-one `q = 41` claim in Theorem 2(a). The premise
is the single-point outward rational certificate for the chosen width. -/
theorem orderOne41_bound {k : ℝ}
    (hcert : tierTangentValue 41 k (fun _ : Fin 1 => 1) (9 / 20) < -1 / 1100) :
    sSup (tierThresholdMargin 41 k (fun _ : Fin 1 => 1) '' Ioo 0 (40 / 41 : ℝ)) < -1 / 1100 :=
  (tierThresholdMargin_sup_le (by norm_num) k (fun _ : Fin 1 => 1)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)).trans_lt hcert

/-- The printed order-two-through-four profiles in Theorem 2(b) and
their three finite interval certificate obligations. -/
theorem prescribed40_bounds
    (h₂ : tierTangentValue 40 10 (![912/1000, 88/1000] : Fin 2 → ℝ) (4455/10000) ≤
      -8338/1000000)
    (h₃ : tierTangentValue 40 10 (![910/1000, 88/1000, 2/1000] : Fin 3 → ℝ) (4455/10000) ≤
      -8293/1000000)
    (h₄ : tierTangentValue 40 10 (![9099/10000, 880/10000, 20/10000, 1/10000] : Fin 4 → ℝ)
      (4455/10000) ≤ -8293/1000000) :
    sSup (tierThresholdMargin 40 10 (![912/1000, 88/1000] : Fin 2 → ℝ) '' Ioo 0 (39 / 40 : ℝ)) ≤
      -8338/1000000 ∧
    sSup (tierThresholdMargin 40 10 (![910/1000, 88/1000, 2/1000] : Fin 3 → ℝ) ''
      Ioo 0 (39 / 40 : ℝ)) ≤ -8293/1000000 ∧
    sSup (tierThresholdMargin 40 10 (![9099/10000, 880/10000, 20/10000, 1/10000] : Fin 4 → ℝ) ''
      Ioo 0 (39 / 40 : ℝ)) ≤ -8293/1000000 := by
  have hbound {r : ℕ} (p : Fin r → ℝ) :
      sSup (tierThresholdMargin 40 10 p '' Ioo 0 (39 / 40 : ℝ)) ≤
        tierTangentValue 40 10 p (4455/10000) :=
    tierThresholdMargin_sup_le (by norm_num) 10 p (by constructor <;> norm_num)
      (by norm_num) (by norm_num)
  exact ⟨(hbound _).trans h₂, (hbound _).trans h₃, (hbound _).trans h₄⟩

theorem prescribed40_extra_orderTwo_bound
    (hcert : tierTangentValue 40 10 (![9/10, 1/10] : Fin 2 → ℝ) (9/20) < -1/1100) :
    sSup (tierThresholdMargin 40 10 (![9/10, 1/10] : Fin 2 → ℝ) '' Ioo 0 (39 / 40 : ℝ)) <
      -1/1100 :=
  (tierThresholdMargin_sup_le (by norm_num) 10 (![9/10, 1/10] : Fin 2 → ℝ)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)).trans_lt hcert

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
