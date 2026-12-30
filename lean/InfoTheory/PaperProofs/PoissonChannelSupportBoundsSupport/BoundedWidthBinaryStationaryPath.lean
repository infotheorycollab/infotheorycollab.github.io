import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryStationaryIFT
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCriticalBranch

/-! # A smooth selection of the optimized binary stationarity equations -/

open Filter Set
open scoped Topology ContDiff

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma binaryEndpointDifference_strictAntiOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (centeredPoissonBinaryEndpointDifference b a) (Icc (1 / 4 : ℝ) (3 / 4)) := by
  let fp := centeredPoissonBinaryEndpointDifference b a
  let P := 2 * b * a + a ^ 2
  let E := fun p => -(∑' n, (poissonPmf ((b + a) ^ 2) n - poissonPmf (b ^ 2) n) ^ 2 /
    twoPointQ (b ^ 2) P p n)
  have hP : 0 < P := by unfold P; positivity
  have hPeq : b ^ 2 + P = (b + a) ^ 2 := by unfold P; ring
  have hD (w : ℝ) (hw : w ∈ Icc (1 / 4 : ℝ) (3 / 4)) : HasDerivAt fp (E w) w := by
    have h := hasDerivAt_poisson_binary_endpoint_difference (sq_pos_of_pos hb) hP
      (show w ∈ Ioo (1 / 8 : ℝ) (7 / 8) from ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    unfold E fp centeredPoissonBinaryEndpointDifference
    rwa [hPeq] at h
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun w hw => (hD w hw).continuousAt.continuousWithinAt) ?_
  intro w hw
  have hw' := interior_subset hw
  rw [(hD w hw').deriv]
  simp only [E, twoPointQ, hPeq]
  have hG := (centered_poisson_binary_gram_ge ha hb hw'.1 hw'.2).2
  have hG' : 0 < 2 * (1 - Real.exp (-(a ^ 2) / 2)) :=
    mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos ha])))
  exact neg_lt_zero.mpr (hG'.trans_le hG)

/-- A choice of the unique local binary stationary pair is C² on the interior
of the width interval. Its two coordinates are the optimized weight and the
central testing critical point. -/
theorem centered_poisson_binary_stationary_contDiffAt_path {aStar : ℝ}
    (haStar : 0 < aStar) (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ δ B D c : ℝ, 0 < δ ∧ δ ≤ aStar / 4 ∧ 0 < B ∧ 0 ≤ D ∧ 0 < c ∧
      ∀ {b : ℝ}, B ≤ b → ∃ β : ℝ → ℝ × ℝ,
        (∀ a ∈ Icc (aStar - δ) (aStar + δ),
          let p := (β a).1
          let t := (β a).2
          let f := centeredBinaryTestingDiv b a p
          p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ t ∈ Ioo (-δ) δ ∧
            |p - 1 / 2| ≤ D / b ∧
            centeredBinaryStationarity b (a, p, t) = (0, 0) ∧
            IsMaxOn (binaryMI (b ^ 2) (2 * b * a + a ^ 2)) (Icc (0 : ℝ) 1) p ∧
            (∀ x ∈ Icc (-δ) δ, HasDerivAt f (deriv f x) x ∧
              HasDerivAt (deriv f) (deriv (deriv f) x) x ∧ deriv (deriv f) x ≤ -c)) ∧
        (∀ a ∈ Ioo (aStar - δ) (aStar + δ), ContDiffAt ℝ 2 β a) := by
  obtain ⟨δ, c, B₀, D, hδ, hδa, hc, hB₀, hD, hbranch⟩ :=
    centered_poisson_binary_critical_branch_at_gauss_root haStar hroot
  let B := max B₀ (4 * D + 1)
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  refine ⟨δ, B, D, c, hδ, hδa, hB, hD, hc, fun {b} hb => ?_⟩
  have hb₀ : B₀ ≤ b := (le_max_left _ _).trans hb
  have hb' : 0 < b := hB.trans_le hb
  have hbD : 4 * D + 1 ≤ b := (le_max_right _ _).trans hb
  have hnear : D / b < 1 / 4 := (div_lt_iff₀ hb').2 (by linarith)
  let S := Icc (aStar - δ) (aStar + δ)
  let T := Ioo (-δ) δ
  let W := Ioo (1 / 4 : ℝ) (3 / 4)
  let R := fun (a : ℝ) (z : ℝ × ℝ) =>
    z.1 ∈ W ∧ z.2 ∈ T ∧ |z.1 - 1 / 2| ≤ D / b ∧
    centeredBinaryStationarity b (a, z) = (0, 0) ∧
    IsMaxOn (binaryMI (b ^ 2) (2 * b * a + a ^ 2)) (Icc (0 : ℝ) 1) z.1 ∧
    (∀ x ∈ Icc (-δ) δ,
      HasDerivAt (centeredBinaryTestingDiv b a z.1) (deriv (centeredBinaryTestingDiv b a z.1) x) x ∧
      HasDerivAt (deriv (centeredBinaryTestingDiv b a z.1))
        (deriv (deriv (centeredBinaryTestingDiv b a z.1)) x) x ∧
      deriv (deriv (centeredBinaryTestingDiv b a z.1)) x ≤ -c)
  have hEx (a : ℝ) (ha : a ∈ S) : ∃ z, R a z := by
    obtain ⟨p, hp, hpstat, hpnear, hopt, hder, t, ht, _⟩ := hbranch ha hb₀
    have hp' : p ∈ W := by
      have hh := abs_lt.mp (hpnear.trans_lt hnear)
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    exact ⟨(p, t), hp', ht.1, hpnear, Prod.ext hpstat ht.2, hopt, hder⟩
  classical
  let β := fun a => if h : a ∈ S then Classical.choose (hEx a h) else (1 / 2, (0 : ℝ))
  have hβ (a : ℝ) (ha : a ∈ S) : R a (β a) := by
    unfold β
    rw [dite_eq_left ha]
    exact Classical.choose_spec (hEx a ha)
  refine ⟨β, hβ, ?_⟩
  intro a ha
  have haS : a ∈ S := Ioo_subset_Icc_self ha
  obtain ⟨hp, ht, _, hZ, _, hdf⟩ := hβ a haS
  have ha' : 0 < a := by linarith only [ha.1, haStar, hδa]
  have htₗ : -a < (β a).2 := by linarith only [ha.1, haStar, hδa, ht.1]
  have htᵣ : (β a).2 < a := by linarith only [ha.1, haStar, hδa, ht.2]
  have hcv : deriv (deriv (centeredBinaryTestingDiv b a (β a).1)) (β a).2 ≠ 0 :=
    ne_of_lt (lt_of_le_of_lt (hdf _ (Ioo_subset_Icc_self ht)).2.2 (neg_lt_zero.mpr hc))
  obtain ⟨γ, hγeq, hγ, hγZ⟩ := centeredBinaryStationarity_implicit_local hb' ha'
    (Ioo_subset_Icc_self hp) htₗ htᵣ hcv 2 (by norm_num)
  have hγmem : ∀ᶠ x in 𝓝 a, (γ x).1 ∈ W ∧ (γ x).2 ∈ T := by
    have hopen : IsOpen (W ×ˢ T) := isOpen_Ioo.prod isOpen_Ioo
    have hmem : γ a ∈ W ×ˢ T := hγeq ▸ ⟨hp, ht⟩
    exact hγ.continuousAt (hopen.mem_nhds hmem)
  have hEq : β =ᶠ[𝓝 a] γ := by
    filter_upwards [Icc_mem_nhds ha.1 ha.2, hγmem, hγZ] with x hx hγx hZ'
    obtain ⟨hpβ, htβ, _, hZβ, _, hdfβ⟩ := hβ x hx
    have hx0 : 0 < x := by linarith only [hx.1, haStar, hδa]
    have hZγ : centeredBinaryStationarity b (x, γ x) = (0, 0) := hZ'.trans hZ
    have hep : (β x).1 = (γ x).1 := (binaryEndpointDifference_strictAntiOn hx0 hb').injOn
      (Ioo_subset_Icc_self hpβ) (Ioo_subset_Icc_self hγx.1)
      ((congrArg Prod.fst hZβ).trans (congrArg Prod.fst hZγ).symm)
    let f := centeredBinaryTestingDiv b x (β x).1
    have ha : StrictAntiOn (deriv f) (Icc (-δ) δ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y hy => (hdfβ y hy).2.1.continuousAt.continuousWithinAt) ?_
      intro y hy
      have hy' := interior_subset hy
      exact lt_of_le_of_lt (hdfβ y hy').2.2 (neg_lt_zero.mpr hc)
    have heβ : deriv f (β x).2 = 0 := congrArg Prod.snd hZβ
    have heγ : deriv f (γ x).2 = 0 := by
      unfold f
      rw [hep]
      exact congrArg Prod.snd hZγ
    exact Prod.ext hep (ha.injOn (Ioo_subset_Icc_self htβ) (Ioo_subset_Icc_self hγx.2)
      (heβ.trans heγ.symm))
  exact hγ.congr_of_eventuallyEq hEq

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_stationary_contDiffAt_path
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
