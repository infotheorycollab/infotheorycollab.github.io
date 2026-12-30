import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPAndComputability
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Log

/-!
# Executable rational dual grids

The cutoff used in Theorem 5 is computed using the natural ceiling logarithm. The rational
grid casts to the real grid in the analytical proof, and its size depends on distortion ratios.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory

/-- The rational cutoff `max(1, ceil(log₂(kℓ)))` used on both penalty axes. -/
def rationalDualCutoff (k l : ℕ) : ℚ :=
  max 1 (Nat.clog 2 (k * l) : ℚ)

theorem rationalDualCutoff_cast {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (rationalDualCutoff k l : ℝ) = max 1 (Nat.ceil (log2 ((k : ℝ) * (l : ℝ))) : ℝ) := by
  have hkl : (0 : ℝ) < (k : ℝ) * (l : ℝ) := by positivity
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow (n : ℕ) : Real.log ((2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 :=
    Real.log_pow _ _
  have hceil : Nat.clog 2 (k * l) = Nat.ceil (log2 ((k : ℝ) * (l : ℝ))) := by
    apply le_antisymm
    · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
      have h := Nat.le_ceil (log2 ((k : ℝ) * (l : ℝ)))
      unfold log2 at h
      have h' := (div_le_iff₀ hlog).mp h
      rw [← hpow] at h'
      exact_mod_cast (Real.log_le_log_iff hkl (by positivity)).mp h'
    · apply Nat.ceil_le.mpr
      unfold log2
      rw [div_le_iff₀ hlog, ← hpow]
      exact Real.log_le_log hkl (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (k * l))
  unfold rationalDualCutoff
  rw [Rat.cast_max, Rat.cast_one, Rat.cast_natCast, hceil]

/-- The number of subintervals on one axis. -/
def rationalDualSubdivisions (M0 D' Dmax γ : ℚ) : ℕ :=
  max 1 (Nat.ceil ((M0 / D') * (16 * (Dmax + D') / γ)))

/-- A rational point with index `i` on one axis of the dual rectangle. -/
def rationalDualPoint (M0 D' Dmax γ : ℚ) (i : ℕ) : ℚ :=
  (i : ℚ) / (rationalDualSubdivisions M0 D' Dmax γ : ℚ) * (M0 / D')

/-- The one-dimensional rational penalty grid, including both endpoints. -/
def rationalDualGrid (M0 D' Dmax γ : ℚ) : Finset ℚ :=
  (Finset.range (rationalDualSubdivisions M0 D' Dmax γ + 1)).image
    (rationalDualPoint M0 D' Dmax γ)

theorem rationalDualSubdivisions_cast (M0 D' Dmax γ : ℚ) :
    rationalDualSubdivisions M0 D' Dmax γ =
      max 1 (Nat.ceil (((M0 : ℝ) / (D' : ℝ)) * (16 * ((Dmax : ℝ) + (D' : ℝ)) / (γ : ℝ)))) := by
  unfold rationalDualSubdivisions
  congr 1
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil (((M0 : ℝ) / (D' : ℝ)) * (16 * ((Dmax : ℝ) + (D' : ℝ)) / (γ : ℝ)))
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil (M0 / D' * (16 * (Dmax + D') / γ))

theorem rationalDualGrid_cast (M0 D' Dmax γ : ℚ) :
    (rationalDualGrid M0 D' Dmax γ).image ((↑) : ℚ → ℝ) =
      dualGrid1D (M0 : ℝ) (D' : ℝ) (Dmax : ℝ) (γ : ℝ) := by
  classical
  unfold rationalDualGrid dualGrid1D
  rw [Finset.image_image, rationalDualSubdivisions_cast]
  apply Finset.image_congr
  intro i _
  simp only [Function.comp_apply, rationalDualPoint, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    rationalDualSubdivisions_cast]

theorem rationalDualGrid_zero (M0 D' Dmax γ : ℚ) : 0 ∈ rationalDualGrid M0 D' Dmax γ := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
  simp [rationalDualPoint]


theorem rationalDualSubdivisions_bound {M0 D' Dmax γ : ℚ}
    (hM : 0 ≤ M0) (hD : 0 < D') (hmax : 0 ≤ Dmax) (hγ : 0 < γ) :
    (rationalDualSubdivisions M0 D' Dmax γ : ℝ) + 1 ≤
      2 + 16 * (M0 : ℝ) * (1 + (Dmax : ℝ) / (D' : ℝ)) / (γ : ℝ) := by
  have hMr : (0 : ℝ) ≤ (M0 : ℝ) := Rat.cast_nonneg.mpr hM
  have hDr : (0 : ℝ) < (D' : ℝ) := Rat.cast_pos.mpr hD
  have hmaxr : (0 : ℝ) ≤ (Dmax : ℝ) := Rat.cast_nonneg.mpr hmax
  have hγr : (0 : ℝ) < (γ : ℝ) := Rat.cast_pos.mpr hγ
  let x : ℝ := (M0 : ℝ) / (D' : ℝ) * (16 * ((Dmax : ℝ) + (D' : ℝ)) / (γ : ℝ))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have he : x = 16 * (M0 : ℝ) * (1 + (Dmax : ℝ) / (D' : ℝ)) / (γ : ℝ) := by
    dsimp [x]
    field_simp [hDr.ne', hγr.ne']
    <;> ring
  rw [rationalDualSubdivisions_cast, ← he]
  change ((max 1 (Nat.ceil x) : ℕ) : ℝ) + 1 ≤ 2 + x
  rw [Nat.cast_max, Nat.cast_one]
  linarith [max_le (show (1 : ℝ) ≤ x + 1 by linarith) (Nat.ceil_lt_add_one hx).le]

theorem rationalDualGrid_card_bound {M0 D' Dmax γ : ℚ}
    (hM : 0 ≤ M0) (hD : 0 < D') (hmax : 0 ≤ Dmax) (hγ : 0 < γ) :
    ((rationalDualGrid M0 D' Dmax γ).card : ℝ) ≤
      2 + 16 * (M0 : ℝ) * (1 + (Dmax : ℝ) / (D' : ℝ)) / (γ : ℝ) := by
  have h : (rationalDualGrid M0 D' Dmax γ).card ≤ rationalDualSubdivisions M0 D' Dmax γ + 1 := by
    unfold rationalDualGrid
    exact Finset.card_image_le.trans (by simp)
  exact (by exact_mod_cast h : ((rationalDualGrid M0 D' Dmax γ).card : ℝ) ≤
    (rationalDualSubdivisions M0 D' Dmax γ : ℝ) + 1).trans
      (rationalDualSubdivisions_bound hM hD hmax hγ)

/-- The estimator is a maximum of a finite nonempty family of rational dual values. -/
def rationalDualEstimate (K CP M0 Dmax γ : ℚ) (D : ℚ × ℚ) (optimum : ℚ × ℚ → ℚ) : ℚ :=
  let grid := rationalDualGrid M0 D.1 Dmax γ ×ˢ rationalDualGrid M0 D.2 Dmax γ
  grid.sup' ⟨(0, 0), Finset.mem_product.mpr ⟨rationalDualGrid_zero _ _ _ _, rationalDualGrid_zero _ _ _ _⟩⟩
    (fun lam => CP - K * optimum lam - (lam.1 * D.1 + lam.2 * D.2))


/-- The rational grid gives the same penalty coverage as the real grid. -/
theorem rationalDualGrid_cover {M0 D' Dmax γ : ℚ}
    (hM : 0 ≤ M0) (hD : 0 < D') (hmax : 0 ≤ Dmax) (hγ : 0 < γ)
    {x : ℝ} (hx : 0 ≤ x) (hcut : x ≤ (M0 : ℝ) / (D' : ℝ)) :
    ∃ g ∈ rationalDualGrid M0 D' Dmax γ, ((Dmax : ℝ) + (D' : ℝ)) * |x - (g : ℝ)| ≤ (γ : ℝ) / 16 := by
  obtain ⟨g, hg, hdist⟩ := dualGrid1D_cover (M0 := (M0 : ℝ)) (D' := (D' : ℝ))
    (Dmax := (Dmax : ℝ)) (γ := (γ : ℝ)) (Rat.cast_nonneg.mpr hM) (Rat.cast_pos.mpr hD)
    (Rat.cast_nonneg.mpr hmax) (Rat.cast_pos.mpr hγ) hx hcut
  rw [← rationalDualGrid_cast] at hg
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨r, hr, hdist⟩

theorem rationalDualGrid_nonneg {M0 D' Dmax γ q : ℚ} (hM : 0 ≤ M0) (hD : 0 < D')
    (hq : q ∈ rationalDualGrid M0 D' Dmax γ) : 0 ≤ (q : ℝ) := by
  apply dualGrid1D_nonneg (M0 := (M0 : ℝ)) (D' := (D' : ℝ))
    (Dmax := (Dmax : ℝ)) (γ := (γ : ℝ)) (Rat.cast_nonneg.mpr hM) (Rat.cast_pos.mpr hD)
  rw [← rationalDualGrid_cast]
  exact Finset.mem_image.mpr ⟨q, hq, rfl⟩

/-- A pointwise rational LP error of `γ/4` and a grid error of `γ/8` suffice
for the printed positive-threshold estimate. -/
theorem rationalDualEstimate_error {K CP M0 Dmax γ : ℚ} {D : ℚ × ℚ}
    (hM : 0 ≤ M0) (hD1 : 0 < D.1) (hD2 : 0 < D.2) (hmax : 0 ≤ Dmax) (hγ : 0 < γ)
    (optimum : ℚ × ℚ → ℚ) (ψ : ℝ × ℝ → ℝ)
    (hbdd : BddAbove (ψ '' Set.Ici 0))
    (h0 : 0 ≤ ψ (0, 0))
    (hcut : ∀ lam : ℝ × ℝ, 0 ≤ lam →
      (¬ (lam.1 ≤ (M0 : ℝ) / (D.1 : ℝ) ∧ lam.2 ≤ (M0 : ℝ) / (D.2 : ℝ))) →
      ψ lam ≤ 0)
    (hlip : ∀ lam g : ℝ × ℝ, 0 ≤ lam → 0 ≤ g →
      |ψ lam - ψ g| ≤ ((Dmax : ℝ) + (D.1 : ℝ)) * |lam.1 - g.1| +
        ((Dmax : ℝ) + (D.2 : ℝ)) * |lam.2 - g.2|)
    (happrox : ∀ g ∈ rationalDualGrid M0 D.1 Dmax γ ×ˢ rationalDualGrid M0 D.2 Dmax γ,
      |((CP - K * optimum g - (g.1 * D.1 + g.2 * D.2) : ℚ) : ℝ) -
          ψ ((g.1 : ℝ), (g.2 : ℝ))| ≤ (γ : ℝ) / 4) :
    |(rationalDualEstimate K CP M0 Dmax γ D optimum : ℝ) - sSup (ψ '' Set.Ici 0)| ≤
      (3 / 8 : ℝ) * (γ : ℝ) := by
  let grid := rationalDualGrid M0 D.1 Dmax γ ×ˢ rationalDualGrid M0 D.2 Dmax γ
  have hz : (0, 0) ∈ grid := Finset.mem_product.mpr
    ⟨rationalDualGrid_zero _ _ _ _, rationalDualGrid_zero _ _ _ _⟩
  have hne : grid.Nonempty := ⟨(0, 0), hz⟩
  let value (g : ℚ × ℚ) : ℚ := CP - K * optimum g - (g.1 * D.1 + g.2 * D.2)
  let estimate : ℝ := (grid.sup' hne value : ℚ)
  have hγr : (0 : ℝ) < (γ : ℝ) := Rat.cast_pos.mpr hγ
  have hgnn (g : ℚ × ℚ) (hg : g ∈ grid) : (0 : ℝ × ℝ) ≤ ((g.1 : ℝ), (g.2 : ℝ)) :=
    ⟨rationalDualGrid_nonneg hM hD1 (Finset.mem_product.mp hg).1,
      rationalDualGrid_nonneg hM hD2 (Finset.mem_product.mp hg).2⟩
  have hle (g : ℚ × ℚ) (hg : g ∈ grid) : (value g : ℝ) ≤ estimate :=
    Rat.cast_le.mpr (Finset.le_sup' value hg)
  have hupper : estimate ≤ sSup (ψ '' Set.Ici 0) + (γ : ℝ) / 4 := by
    obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_sup' hne value
    have hs := le_csSup hbdd ⟨((g.1 : ℝ), (g.2 : ℝ)), hgnn g hg, rfl⟩
    have ha := (abs_le.mp (happrox g hg)).2
    change ((grid.sup' hne value : ℚ) : ℝ) ≤ _
    rw [heq]
    change (value g : ℝ) - ψ ((g.1 : ℝ), (g.2 : ℝ)) ≤ (γ : ℝ) / 4 at ha
    linarith
  have hlower : sSup (ψ '' Set.Ici 0) ≤ estimate + (3 / 8 : ℝ) * (γ : ℝ) := by
    have hψne : (ψ '' Set.Ici (0 : ℝ × ℝ)).Nonempty := ⟨ψ (0, 0), ⟨(0, 0), Set.mem_Ici.mpr (by exact le_rfl), rfl⟩⟩
    apply csSup_le hψne
    rintro _ ⟨lam, hlam, rfl⟩
    by_cases hrect : lam.1 ≤ (M0 : ℝ) / (D.1 : ℝ) ∧ lam.2 ≤ (M0 : ℝ) / (D.2 : ℝ)
    · obtain ⟨g1, hg1, hc1⟩ := rationalDualGrid_cover hM hD1 hmax hγ hlam.1 hrect.1
      obtain ⟨g2, hg2, hc2⟩ := rationalDualGrid_cover hM hD2 hmax hγ hlam.2 hrect.2
      let g : ℚ × ℚ := (g1, g2)
      have hg : g ∈ grid := Finset.mem_product.mpr ⟨hg1, hg2⟩
      have hp := (abs_le.mp (hlip lam ((g.1 : ℝ), (g.2 : ℝ)) hlam (hgnn g hg))).2
      have ha := (abs_le.mp (happrox g hg)).1
      have hm := hle g hg
      change (value g : ℝ) - ψ ((g.1 : ℝ), (g.2 : ℝ)) ≥ -((γ : ℝ) / 4) at ha
      dsimp only [g] at hp
      linarith
    · have hcut' := hcut lam hlam hrect
      have ha := (abs_le.mp (happrox (0, 0) hz)).1
      change (value (0, 0) : ℝ) - ψ ((0 : ℚ), (0 : ℚ)) ≥ -((γ : ℝ) / 4) at ha
      simp only [Rat.cast_zero] at ha
      have hm := hle (0, 0) hz
      linarith
  change |estimate - sSup (ψ '' Set.Ici 0)| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
