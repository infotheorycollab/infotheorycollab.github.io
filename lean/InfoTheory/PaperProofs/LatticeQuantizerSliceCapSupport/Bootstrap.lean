import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.ParityExact
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.SliceBody

/-! The per-lattice form of Corollary 1: for every lattice whose Voronoi cell has volume `1`,
second moment `D < D_hi`, and every directional second moment `> g_lo`, the envelope check
forces `G(Λ) ≥ L - M_tot A_d - N_d e + 2q(T - D_hi)`. -/

open Set MeasureTheory intervalIntegral Real
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

variable {d : ℕ}

/-- The radial profile `L - s²/d + 2^{d+1} q (4R² - 4s²)_+` integrated over the Voronoi cell. -/
def kprof (d : ℕ) (L R q s : ℝ) : ℝ :=
  L - s ^ 2 / d + 2 ^ (d + 1) * q * max (4 * R ^ 2 - 4 * s ^ 2) 0

theorem kprof_continuous (d : ℕ) (L R q : ℝ) : Continuous (kprof d L R q) := by
  unfold kprof; fun_prop

theorem kprof_integral (hd : 0 < d) (L R q x : ℝ) :
    ∫ s in (0 : ℝ)..x, kprof d L R q s * s ^ (d - 1) =
      Pfun d L 1 x + 2 ^ (d + 1) * q * Psirad d R x := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : ∀ s : ℝ, kprof (m + 1) L R q s * s ^ m =
      (L * s ^ m - s ^ (m + 2) / ((m : ℝ) + 1)) +
        2 ^ (m + 1 + 1) * q * (max (4 * R ^ 2 - 4 * s ^ 2) 0 * s ^ m) := fun s => by
    unfold kprof; push_cast; ring
  simp_rw [e]
  have hc1 : Continuous fun s : ℝ => L * s ^ m - s ^ (m + 2) / ((m : ℝ) + 1) := by fun_prop
  have hc2 : Continuous fun s : ℝ => 2 ^ (m + 1 + 1) * q * (max (4 * R ^ 2 - 4 * s ^ 2) 0 * s ^ m) := by
    fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hP : ∫ s in (0 : ℝ)..x, (L * s ^ m - s ^ (m + 2) / ((m : ℝ) + 1)) = Pfun (m + 1) L 1 x := by
    have i1 : Continuous fun s : ℝ => L * s ^ m := by fun_prop
    have i2 : Continuous fun s : ℝ => s ^ (m + 2) / ((m : ℝ) + 1) := by fun_prop
    rw [intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow, integral_pow]
    unfold Pfun
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hP]
  rfl

/-- `N_d = 2(2^d - 1)`. -/
def Nd (d : ℕ) : ℝ := 2 * (2 ^ d - 1)

/-- **Corollary 1, per-lattice form**, given the cited `BrunnSlices` and `PolarFacetAveraging`. -/
theorem bootstrap_lattice (hB : BrunnSlices) (hPF : PolarFacetAveraging) (hd : 2 ≤ d)
    (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hV1 : volume (voronoi Λ) = 1) {glo Dhi L b R q e : ℝ}
    (hiso : 0 < q → ∀ u : Sp d, ‖u‖ = 1 → glo < ∫ x in voronoi Λ, ⟪u, x⟫_ℝ ^ 2)
    (hD : ∫ x in voronoi Λ, ‖x‖ ^ 2 < Dhi)
    (hL : 0 < L) (hb : 0 < b) (hR : 0 < R) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hc : R ^ 2 ≤ (d : ℝ) * L) (hcb : (d : ℝ) * L < b ^ 2) (hbL : b ^ 2 < ((d : ℝ) + 2) * L)
    (henv : ∀ h ∈ Ioc (0 : ℝ) b, Hd d (kappa (d - 1)) L b h - DeltaT d (kappa (d - 1)) R q h -
        q * max (4 * R ^ 2 - Dhi - 4 * h ^ 2 + 4 * h * Kslice d glo h) 0 ≤ e) :
    L - Mtot d L b R q * ((d : ℝ) * kappa d) - Nd d * e + 2 * q * (4 * R ^ 2 - Dhi) ≤
      (∫ x in voronoi Λ, ‖x‖ ^ 2) / d := by
  classical
  set V := voronoi Λ with hVdef
  set D := ∫ x in V, ‖x‖ ^ 2 with hDdef
  set κ := kappa (d - 1) with hκ
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hRb : R < b := lt_of_pow_lt_pow_left₀ 2 hb.le (by linarith)
  obtain ⟨S, hS, h0S, hcard, hSrel⟩ := exists_residueSys_rel Λ
  obtain ⟨Rs, hRs⟩ := exists_relFinset Λ
  have hVeq := voronoi_eq_rel Λ Rs hRs
  have hK := voronoi_isCompact Λ
  have hconv := voronoi_convex Λ
  have hsymm : ∀ x ∈ V, -x ∈ V := fun x hx => neg_mem_voronoi hx
  have : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ, hV1]; exact ENNReal.one_lt_top⟩
  let P : Sp d → ℝ := fun v => max (4 * R ^ 2 - D - ‖v‖ ^ 2 + 2 * ∫ x in V, |⟪v, x⟫_ℝ|) 0
  have hP0 : ∀ v, 0 ≤ P v := fun v => le_max_right _ _
  have hPn : ∀ v, P (-v) = P v := fun v => by
    simp only [P, norm_neg, inner_neg_left, abs_neg]
  -- the envelope bound on each relevant vector
  have hfacet : ∀ v, IsRel Λ v → ∀ r : ℝ, 0 ≤ r → fcone d κ L b R q (‖v‖ / 2) r ≤ e + q * P v := by
    intro v hv r hr
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv.2.1
    have hh : 0 < ‖v‖ / 2 := by positivity
    refine (envelope d hd (kappa_nonneg _) hL hb hR hq hc hcb hbL hh hr).trans ?_
    have hePq : 0 ≤ e + q * P v := add_nonneg he (mul_nonneg hq (hP0 v))
    refine max_le hePq ?_
    by_cases hhb : ‖v‖ / 2 ≤ b
    · have hen := henv (‖v‖ / 2) ⟨hh, hhb⟩
      rcases hq.eq_or_lt with hq0 | hqp
      · rw [← hq0, zero_mul, sub_zero] at hen
        rw [← hq0, zero_mul, add_zero]
        exact hen
      set u : Sp d := ‖v‖⁻¹ • v with hu_def
      have hu : ‖u‖ = 1 := by rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
      have hinner : ∀ x : Sp d, |⟪u, x⟫_ℝ| = ‖v‖⁻¹ * |⟪v, x⟫_ℝ| := fun x => by
        rw [hu_def, real_inner_smul_left, abs_mul, abs_inv, abs_norm]
      have hslab : ∀ x ∈ V, |⟪u, x⟫_ℝ| ≤ ‖v‖ / 2 := fun x hx => by
        have h1 := voronoi_slab hx hv.1
        rw [hinner, inv_mul_le_iff₀ hvn]
        calc |⟪v, x⟫_ℝ| ≤ ‖v‖ ^ 2 / 2 := h1
          _ = ‖v‖ * (‖v‖ / 2) := by ring
      have hKs := Kslice_le hB hd hK hconv hsymm hV1 hu hslab (hiso hqp u hu)
      have hEu : ∫ x in V, |⟪u, x⟫_ℝ| = ‖v‖⁻¹ * ∫ x in V, |⟪v, x⟫_ℝ| := by
        rw [← MeasureTheory.integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall hinner)
      have h4 : 4 * (‖v‖ / 2) * Kslice d glo (‖v‖ / 2) ≤ 2 * ∫ x in V, |⟪v, x⟫_ℝ| := by
        have := mul_le_mul_of_nonneg_left hKs (by positivity : (0 : ℝ) ≤ 2 * ‖v‖)
        rw [hEu] at this
        calc 4 * (‖v‖ / 2) * Kslice d glo (‖v‖ / 2) = 2 * ‖v‖ * Kslice d glo (‖v‖ / 2) := by ring
          _ ≤ 2 * ‖v‖ * (‖v‖⁻¹ * ∫ x in V, |⟪v, x⟫_ℝ|) := this
          _ = 2 * ∫ x in V, |⟪v, x⟫_ℝ| := by field_simp
      have hmono : max (4 * R ^ 2 - Dhi - 4 * (‖v‖ / 2) ^ 2 + 4 * (‖v‖ / 2) * Kslice d glo (‖v‖ / 2)) 0
          ≤ P v := by
        refine max_le_max ?_ le_rfl
        have : 4 * (‖v‖ / 2) ^ 2 = ‖v‖ ^ 2 := by ring
        linarith
      have := mul_le_mul_of_nonneg_left hmono hq
      linarith
    · push Not at hhb
      have h1 : Hd d κ L b (‖v‖ / 2) = 0 := by
        rw [Hd, if_neg (by linarith)]
      have h2 : DeltaT d κ R q (‖v‖ / 2) = 0 := by
        rw [DeltaT, if_neg (by linarith)]
      rw [h1, h2, sub_zero]
      exact hePq
  -- feed the facet bound into the cited polar averaging
  have hkey : ∀ v ∈ Rs, ∀ r : ℝ, 0 ≤ r →
      ∫ t in (0 : ℝ)..r, omegaD d (kappa (d - 1)) t *
        ((∫ s in (0 : ℝ)..(‖v‖ / 2 * √(1 + t ^ 2)), kprof d L R q s * s ^ (d - 1)) -
          Mtot d L b R q) ≤ e + q * P v := by
    intro v hv r hr
    have hh : 0 ≤ ‖v‖ / 2 := by positivity
    have hf := fcone_eq_integral d hd κ L b R q hR hh r
    have heq : ∫ t in (0 : ℝ)..r, omegaD d (kappa (d - 1)) t *
        ((∫ s in (0 : ℝ)..(‖v‖ / 2 * √(1 + t ^ 2)), kprof d L R q s * s ^ (d - 1)) -
          Mtot d L b R q) = fcone d κ L b R q (‖v‖ / 2) r := by
      rw [hf]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [kprof_integral hd0, Kprof_eq d hd0 L b R q hR (by positivity)]
    rw [heq]
    exact hfacet v ((hRs v).mp hv) r hr
  have hbd : Bornology.IsBounded {x : Sp d | ∀ v ∈ Rs, ⟪x, v⟫_ℝ ≤ ‖v‖ ^ 2 / 2} := by
    rw [← hVeq]; exact voronoi_isBounded Λ
  have hfeet : ∀ v ∈ Rs, ∀ w ∈ Rs, ⟪(2⁻¹ : ℝ) • v, w⟫_ℝ ≤ ‖w‖ ^ 2 / 2 := fun v hv w hw =>
    (mem_voronoi_iff Λ _).mp ((hRs v).mp hv).foot w ((hRs w).mp hw).1
  have hmain := hPF d hd Rs (fun v hv => ((hRs v).mp hv).2.1) hbd hfeet (kprof d L R q)
    (kprof_continuous d L R q) (Mtot d L b R q) (fun v => e + q * P v) hkey
  rw [← hVeq] at hmain
  -- evaluate the radial integral over the cell
  have hint2 : Integrable (fun x : Sp d => ‖x‖ ^ 2) (volume.restrict V) :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hK
  have hintm : Integrable (fun x : Sp d => max (4 * R ^ 2 - 4 * ‖x‖ ^ 2) 0) (volume.restrict V) :=
    (by fun_prop : Continuous fun x : Sp d => max (4 * R ^ 2 - 4 * ‖x‖ ^ 2) 0).continuousOn.integrableOn_compact hK
  set Ψ := ∫ y in V, max (4 * R ^ 2 - 4 * ‖y‖ ^ 2) 0 with hΨ
  have hkint : ∫ x in V, kprof d L R q ‖x‖ = L - D / d + 2 ^ (d + 1) * q * Ψ := by
    have i3 : Integrable (fun x : Sp d => ‖x‖ ^ 2 / d) (volume.restrict V) := hint2.div_const _
    have i1 : Integrable (fun x : Sp d => L - ‖x‖ ^ 2 / d) (volume.restrict V) :=
      (integrable_const L).sub i3
    have i2 : Integrable (fun x : Sp d => 2 ^ (d + 1) * q * max (4 * R ^ 2 - 4 * ‖x‖ ^ 2) 0)
        (volume.restrict V) := hintm.const_mul _
    have e1 : (fun x : Sp d => kprof d L R q ‖x‖) =
        fun x => (L - ‖x‖ ^ 2 / d) + 2 ^ (d + 1) * q * max (4 * R ^ 2 - 4 * ‖x‖ ^ 2) 0 := rfl
    rw [e1, MeasureTheory.integral_add i1 i2, MeasureTheory.integral_sub (integrable_const L) i3,
      MeasureTheory.integral_div, MeasureTheory.integral_const_mul, setIntegral_const]
    simp [Measure.real, hV1, hDdef, hΨ]
  rw [hkint] at hmain
  -- count relevant vectors and fold onto parity classes
  have hRsum : ∑ v ∈ Rs, (e + q * P v) ≤ Nd d * e + 2 * q * ∑ s ∈ S.erase 0, P s := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hc1 := rel_sum_le S hSrel Rs (fun v hv => (hRs v).mp hv) (fun _ => (1 : ℝ))
      (fun _ => zero_le_one) (fun _ => rfl)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hc1
    have hc2 : ((S.erase 0).card : ℝ) ≤ 2 ^ d - 1 := by
      rw [Finset.card_erase_of_mem h0S]
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
      have : (S.card : ℝ) ≤ 2 ^ d := by exact_mod_cast hcard
      rw [Nat.cast_sub h1]
      push_cast
      linarith
    have hP2 := rel_sum_le S hSrel Rs (fun v hv => (hRs v).mp hv) P hP0 hPn
    have h3 : (Rs.card : ℝ) * e ≤ Nd d * e :=
      mul_le_mul_of_nonneg_right (by unfold Nd; linarith) he
    have h4 := mul_le_mul_of_nonneg_left hP2 hq
    linarith
  have hpar := parity_exact Λ hV1 hS h0S (4 * R ^ 2)
  have C := mul_le_mul_of_nonneg_left hpar (by positivity : (0 : ℝ) ≤ 2 * q)
  have E : (2 : ℝ) ^ (d + 1) * q * Ψ = 2 * q * (2 ^ d * Ψ) := by ring
  have F : 2 * q * (4 * R ^ 2 - Dhi) ≤ 2 * q * (4 * R ^ 2 - D) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
