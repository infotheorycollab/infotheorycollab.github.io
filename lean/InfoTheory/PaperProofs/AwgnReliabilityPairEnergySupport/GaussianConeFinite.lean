import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianConeCompactShell
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianConePreparation

/-! The finite-block cone estimate for the actual Gaussian ML error. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open InfoTheory InfoTheory.Known.GaussianChannel
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- The blocklength-independent coefficient in the compact-shell bound. -/
def gaussianConeShellCoefficient (P δ τ c : ℝ) : ℝ :=
  let β := Real.sqrt (1 + P / 4)
  let a₀ := P / 4 * δ ^ 2 / (1 + P / 4)
  let c₀ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-Real.sqrt P - 1 / 2) *
    (Real.exp (-β - 1 / 2) / (5 * β))
  let c₁ := Real.exp (-3 - c / (1 / (2 * (1 + P / 4)))) / 2
  let c₂ := Real.exp ((2 * c / (a₀ / 4) ^ 2) / τ) / Real.sqrt (a₀ / 2)
  (1 + c₂ / c₁) * (1 + Real.exp (-(Real.log τ) / 2)) / (c₀ * c₁)

theorem gaussianConeShellCoefficient_pos {P δ τ c : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    0 < gaussianConeShellCoefficient P δ τ c := by
  unfold gaussianConeShellCoefficient
  positivity

/-- The classic spherical coordinate density applied to the normalized
surface measure in dimension `n`. -/
def SphericalCoordinateLaw (n : ℕ) : Prop :=
  let β := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let σ := (β univ)⁻¹ • β
  let ν := σ.map (fun w => w.val.ofLp)
  ∀ e, OnUnitSphere e → ν.map (fun w => innerProd w e) = sphereCoordinateDensity n

/-- Sum the compact-shell estimate over every transmitted word and restore
the distant and antipodal contributions. -/
theorem gaussian_cone_lifted_energy_le {n L : ℕ} (hn : 6 ≤ n) (hL₀ : 1 ≤ L)
    (D : AwgnCode (n + 1) L) {P R F Ft δ τ c : ℝ}
    (hP : 0 < P) (hR : 0 < R) (hFt : 0 < Ft) (hFt₁ : Ft ≤ P / 4) (hFtF : Ft ≤ F)
    (hδ : 0 < δ) (hδd : δ ≤ Ft / P) (hτ : 0 < τ)
    (hL : L ≤ Mn n R) (hSphere : SphericalCoordinateLaw n)
    (hPower : ∀ k, sqNorm (D.encoder k) = (n : ℝ) * P)
    (hSep : ∀ j k, j ≠ k → 8 * (n : ℝ) * Ft ≤ sqDist (D.encoder j) (D.encoder k))
    (hMax : ∀ z k, awgnBlockLLR 1 1 (D.encoder k) z ≤
      awgnBlockLLR 1 1 (D.encoder (D.decoder z)) z)
    (hError : ∀ i, (awgnErrorProb D 1 i).toReal ≤ 4 * Real.exp (-(n : ℝ) * F))
    (hCcap : gaussianShellThresholdVariation P δ ≤ c)
    (hCmid : 1 / δ ^ 2 + 1 / δ ^ 5 ≤ c)
    (hCcapSmall : c / (n : ℝ) ≤ 1 / (2 * (1 + P / 4)))
    (hCmidSmall : c / (n : ℝ) ≤ (P / 4 * δ ^ 2 / (1 + P / 4)) / 4)
    (hCSepSmall : c / (n : ℝ) ≤ δ)
    (hAxialPos : 1 / (n : ℝ) < Real.sqrt P * δ / 2) :
    let lam := max (1 - muP Ft (R + (F - Ft)) P) ((1 + P / 4) * τ)
    let gap := max 0 (R + Real.log lam / 2)
    pairEnergy D.encoder ≤
      2 * Real.exp (-(n : ℝ) * Ft) + (12 * gaussianConeShellCoefficient P δ τ c) *
        (n : ℝ) ^ 5 * Real.exp (-(n : ℝ) * (F - gap)) := by
  classical
  intro lam gap
  let E := (n : ℝ) * P
  let R' := R + (F - Ft)
  let d := 4 * Ft / P
  let Q := gaussianConeShellCoefficient P δ τ c
  let Φ := Real.exp ((n : ℝ) * gap)
  have hn₀ : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hn' : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hE : 0 < E := mul_pos hn' hP
  have hR' : 0 < R' := add_pos_of_pos_of_nonneg hR (sub_nonneg.mpr hFtF)
  have hd : 0 < d := by unfold d; positivity
  have hδd' : δ ≤ d / 4 := by
    rw [show d / 4 = Ft / P by unfold d; field_simp [hP.ne'] <;> ring]
    exact hδd
  have hCSepSmall' : c / (n : ℝ) ≤ d / 4 := hCSepSmall.trans hδd'
  have hQ : 0 < Q := gaussianConeShellCoefficient_pos hP hδ
  apply gaussian_pairEnergy_le_of_rows hL₀ D.encoder
  intro i
  let p := (awgnErrorProb D 1 i).toReal
  let W := Q * (n : ℝ) ^ 4 * p * Φ
  obtain ⟨T, hAlign, _⟩ := gaussian_shell_align_transmitted hE (D.encoder i) (hPower i)
  let v (j : Fin L) (l : Fin (n + 1)) := T (WithLp.toLp 2 (D.encoder j)) l / Real.sqrt E
  obtain ⟨hv, hPair, hAxis⟩ := gaussian_shell_rotated_geometry T D.encoder i hE hPower hAlign
  let x (j : Fin L) := 1 - innerProd (v i) (v j)
  let w (j : Fin L) := Real.exp (-(n : ℝ) * (P / 4 * x j))
  let S := (Finset.univ.erase i).filter (fun j =>
    P / 4 * x j < F + R ∧ -1 + d / 4 ≤ innerProd (v i) (v j))
  have hIP (j k : Fin L) (hjk : j ≠ k) : innerProd (v j) (v k) ≤ 1 - d := by
    have h := hSep j k hjk
    rw [hPair] at h
    apply le_of_mul_le_mul_left _ hE
    rw [mul_sub, mul_one]
    have hEd : E * d = 4 * (n : ℝ) * Ft := by unfold E d; field_simp [hP.ne'] <;> ring
    rw [hEd]
    linarith only [h]
  have hWeight (j : Fin L) : Real.exp (-sqDist (D.encoder i) (D.encoder j) / 8) = w j := by
    rw [hPair]
    unfold w x E
    congr 1
    ring
  have hAxisEq (j : Fin L) : x j = 1 - v j (Fin.last n) := by
    have h := (hPair i j).symm.trans (hAxis j)
    change 2 * E * x j = 2 * E * (1 - v j (Fin.last n)) at h
    exact mul_left_cancel₀ (by positivity : 2 * E ≠ 0) h
  have hS (j : Fin L) (hj : j ∈ S) : δ ≤ x j ∧ x j ≤ 2 - δ ∧ x j ≤ 4 * (Ft + R') / P := by
    obtain ⟨hjᵢ, hCut, hAnti⟩ := Finset.mem_filter.mp hj
    have hij : i ≠ j := (Finset.mem_erase.mp hjᵢ).1.symm
    have hXlo : d ≤ x j := by unfold x; linarith only [hIP i j hij]
    have hXhi : x j ≤ 2 - δ := by unfold x; linarith only [hAnti, hδd']
    have hXcut : x j ≤ 4 * (Ft + R') / P := by
      apply (le_div_iff₀ hP).mpr
      unfold R'
      linarith only [hCut]
    exact ⟨(hδd'.trans (by linarith only [hd])).trans hXlo, hXhi, hXcut⟩
  have hGrid (k : ℕ) (_hk : k ≤ 2 * n) :
      (∑ j ∈ S.filter (fun j => ⌊(n : ℝ) * x j⌋₊ = k), w j) ≤ W := by
    let I := S.filter (fun j => ⌊(n : ℝ) * x j⌋₊ = k)
    by_cases hNE : I.Nonempty
    · obtain ⟨j₀, hj₀, hj₀k, hAnchor⟩ :=
        gaussian_shell_grid_anchor n hn₀ S x k hNE (fun j hj => hδ.le.trans (hS j hj).1)
      let z := x j₀
      let J : Fin I.card ↪ Fin L := I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
      have hJI (l : Fin I.card) : J l ∈ I := (I.equivFin.symm l).property
      have hJS (l : Fin I.card) : J l ∈ S := (Finset.mem_filter.mp (hJI l)).1
      have hJᵢ (l : Fin I.card) : i ≠ J l :=
        (Finset.mem_erase.mp (Finset.mem_filter.mp (hJS l)).1).1.symm
      have hQₖ : 1 ≤ I.card := Finset.card_pos.mpr hNE
      have hCount : (I.card : ℝ) - 1 ≤ Real.exp ((n : ℝ) * R) := by
        have hI : I.card ≤ L := by simpa using Finset.card_le_univ I
        have hCeil : (Mn n R : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
          Nat.ceil_lt_add_one (Real.exp_pos _).le
        have hCast : (I.card : ℝ) ≤ (Mn n R : ℝ) := by exact_mod_cast hI.trans hL
        linarith only [hCast, hCeil]
      have hShell (l : Fin I.card) :
          z ≤ 1 - v (J l) (Fin.last n) ∧ 1 - v (J l) (Fin.last n) ≤ 2 - δ ∧
          |1 - v (J l) (Fin.last n) - z| ≤ 1 / (n : ℝ) := by
        rw [← hAxisEq]
        obtain ⟨hmin, hmesh⟩ := hAnchor (J l) (hJS l) (Finset.mem_filter.mp (hJI l)).2
        exact ⟨hmin, (hS (J l) (hJS l)).2.1,
          (by rw [abs_of_nonneg (sub_nonneg.mpr hmin)]; exact hmesh.le)⟩
      have hLocal := gaussian_cone_compact_shell_energy_le hn hQₖ D i J hJᵢ
        hP hR' hFt hFt₁ hδ hτ hPower hSep hMax T hAlign
        (hS j₀ hj₀).1 (hS j₀ hj₀).2.1 (hS j₀ hj₀).2.2 hCount hCcap hCmid
        hCcapSmall hCmidSmall hCSepSmall' hAxialPos hShell hSphere
      have hSum : (∑ j ∈ I, w j) = ∑ l : Fin I.card, w (J l) := by
        rw [← Finset.sum_attach]
        exact (Equiv.sum_comp I.equivFin.symm (fun l : I => w l)).symm
      change (∑ j ∈ I, w j) ≤ W
      rw [hSum]
      simp_rw [← hWeight]
      exact hLocal
    · change (∑ j ∈ I, w j) ≤ W
      rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg hQ.le (pow_nonneg hn'.le _))
        ENNReal.toReal_nonneg) (Real.exp_pos _).le
  have hCompact : ∑ j ∈ S, w j ≤ ((2 * n + 1 : ℕ) : ℝ) * W :=
    gaussian_shell_grid_sum_le n S x w (fun j hj => by linarith only [(hS j hj).2.1, hδ]) hGrid
  have hRow := gaussian_cone_row_le_of_shells v hv hL hP hFtF (fun j k h => hIP j k h)
    i hCompact
  simp_rw [hWeight]
  refine hRow.trans ?_
  apply add_le_add le_rfl
  have hCountLine : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by push_cast; linarith only [hnR]
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg (mul_nonneg hQ.le (pow_nonneg hn'.le _))
    ENNReal.toReal_nonneg) (Real.exp_pos _).le
  calc
    _ ≤ (3 * (n : ℝ)) * W := mul_le_mul_of_nonneg_right hCountLine hW
    _ = (3 * (n : ℝ) * (Q * (n : ℝ) ^ 4 * Φ)) * p := by unfold W; ring
    _ ≤ (3 * (n : ℝ) * (Q * (n : ℝ) ^ 4 * Φ)) * (4 * Real.exp (-(n : ℝ) * F)) :=
      mul_le_mul_of_nonneg_left (hError i) (by positivity)
    _ = _ := by
      unfold Φ Q
      rw [show -(n : ℝ) * (F - gap) = (n : ℝ) * gap + (-(n : ℝ) * F) by ring, Real.exp_add]
      ring


/-- The actual finite-block cone-shell inequality follows from the
classical coordinate projection law for the uniform sphere. -/
theorem spherical_disintegration_input_of_coordinate_law
    (hSphere : ∀ n ≥ 6, SphericalCoordinateLaw n) : SphericalDisintegrationInput := by
  constructor
  intro P R η τ hP hR hη hτ
  obtain ⟨K, Nprep, hK, hPrep⟩ := awgn_cone_lift_near_optimal hR hP hη
  let k := Nat.ceil (Real.log 8 / R)
  let M := max 5 (Nat.ceil K)
  let δ := min 1 (η / (2 * P))
  let qCap := 1 / (2 * (1 + P / 4))
  let qLens := (P / 4 * δ ^ 2 / (1 + P / 4)) / 4
  let qAxial := Real.sqrt P * δ / 2
  let q := min δ (min qCap (min qLens qAxial))
  let c := max (gaussianShellThresholdVariation P δ) (1 / δ ^ 2 + 1 / δ ^ 5)
  let Cₛ := 12 * gaussianConeShellCoefficient P δ τ c
  let Cshort := 2 * Real.exp ((k : ℝ) * R + (14 * (k : ℝ) + 10) * P / 8)
  let A := max 1 (Cshort * (2 + Cₛ))
  let Clog := (Real.log A + (k : ℝ) * R) / Real.log 2 + (M : ℝ)
  let C := max K Clog
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hq : 0 < q := lt_min hδ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hCs : 0 ≤ Cₛ :=
    mul_nonneg (by norm_num) (gaussianConeShellCoefficient_pos hP hδ).le
  obtain ⟨N, hN⟩ := exists_nat_gt (max c 1 / q)
  let N₀ := max 6 (max Nprep (max (2 * k + 2) N))
  refine ⟨C, N₀, hK.trans_le (le_max_left _ _), ?_⟩
  intro n hn hFn
  obtain ⟨hn₆, hn⟩ := max_le_iff.mp hn
  obtain ⟨hnPrep, hn⟩ := max_le_iff.mp hn
  obtain ⟨hnShort, hnN⟩ := max_le_iff.mp hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDiv {b : ℝ} (hb : b ≤ max c 1) : b / (n : ℝ) < q := by
    apply (div_lt_iff₀ hn').mpr
    have h := (div_lt_iff₀ hq).mp (hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hnN))
    simpa only [mul_comm q (n : ℝ)] using hb.trans_lt h
  have hSmall := (hDiv (le_max_left c 1)).le
  have hδSmall : c / (n : ℝ) ≤ δ := hSmall.trans (min_le_left _ _)
  have hCapSmall : c / (n : ℝ) ≤ qCap :=
    hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLensSmall : c / (n : ℝ) ≤ qLens :=
    hSmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hAxialPos : 1 / (n : ℝ) < qAxial :=
    (hDiv (le_max_right c 1)).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨L, D, Ft, hL, hL', hLbig, hPower, hMax, hError, hSep, hFtlo, hFthi, hFtFn, hLoss⟩ :=
    hPrep n hnPrep hFn
  have hL₀ : 1 ≤ L := by omega
  have hFt : 0 < Ft := (by positivity : 0 < η / 2).trans_le hFtlo
  have hδd : δ ≤ Ft / P := by
    calc
      δ ≤ η / (2 * P) := min_le_right _ _
      _ = (η / 2) / P := by rw [div_div]
      _ ≤ Ft / P := div_le_div_of_nonneg_right hFtlo hP.le
  let lam := max (1 - muP Ft (R + (Fn n R P - Ft)) P) ((1 + P / 4) * τ)
  let gap := max 0 (R + Real.log lam / 2)
  have hLifted : pairEnergy D.encoder ≤
      2 * Real.exp (-(n : ℝ) * Ft) + Cₛ * (n : ℝ) ^ 5 * Real.exp (-(n : ℝ) * (Fn n R P - gap)) :=
    gaussian_cone_lifted_energy_le hn₆ hL₀ D hP hR hFt hFthi.le hFtFn hδ hδd hτ hL'
      (hSphere n hn₆) hPower hSep hMax hError (le_max_left _ _) (le_max_right _ _)
      hCapSmall hLensSmall hδSmall hAxialPos
  have hKM : K ≤ (M : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast (le_max_right 5 (Nat.ceil K)))
  have hEnergy : Smin (n - k) (Mn (n - k) R) P ≤
      (Cshort * (2 + Cₛ)) * ((n : ℝ) + 1) ^ M * Real.exp (-(n : ℝ) * (Fn n R P - gap)) :=
    gaussian_cone_finite_step_of_lifted_energy hR hP (le_max_left _ _) hCs hnShort hL hL'
      hKM (le_max_left _ _) hLoss D.encoder hPower hLifted
  have hEnergy' : Smin (n - k) (Mn (n - k) R) P ≤
      A * ((n : ℝ) + 1) ^ M * Real.exp (-(n : ℝ) * (Fn n R P - gap)) :=
    hEnergy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le)
  have hDim : 1 ≤ n - k := by omega
  have hLog := cone_finite_log_of_energy_upper hDim hR hP (le_max_left _ _)
    (smin_pos_rate hDim hR hP) hEnergy'
  have hLog₀ : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hErrorBound {a : ℝ} (ha : a ≤ C) :
      a * Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ C * Real.log ((n : ℝ) + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hLog₀) hn'.le
  refine ⟨Ft, hFt.le, hFthi.le, hFtFn, hLoss.trans (hErrorBound (le_max_left _ _)), ?_⟩
  change Fn n R P - max (R + (1 / 2 : ℝ) * Real.log lam) 0 ≤
    Gn (n - k) R P + C * Real.log ((n : ℝ) + 1) / (n : ℝ)
  have hGap : max (R + (1 / 2 : ℝ) * Real.log lam) 0 = gap := by
    unfold gap
    rw [max_comm]
    congr 1
    ring
  rw [hGap]
  exact hLog.trans (add_le_add le_rfl (hErrorBound (le_max_right _ _)))

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
