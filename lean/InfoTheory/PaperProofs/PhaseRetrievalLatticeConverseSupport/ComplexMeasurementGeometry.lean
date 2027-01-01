import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexProjectedMagnitude
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.MinkowskiSharpness

open MeasureTheory Matrix Set Module InnerProductSpace
open scoped ENNReal RealInnerProductSpace ComplexOrder

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Minkowski's textbook bound applied to the particular realified measurement lattice.
    The squared form is convenient for comparing the exact graph energy. -/
theorem gaussian_phase_retrieval_minkowski_sq {m d : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin d) ℂ) (x : Fin d → ℂ) (N : ℝ)
    (hA : IsUnit (Aᴴ * A).det) :
    let P := nullProjector A
    let D := magnitudeDiagonal (measuredVector A x)
    ∃ u : Fin m → GaussianInt, u ≠ 0 ∧
      ‖WithLp.toLp 2 (gaussianLatticeVector P D N u)‖^2 ≤
        (2 * m : ℕ) * (((1 + N^2 • (D * P * D) : Matrix (Fin m) (Fin m) ℂ).det.re)^2) ^
          (((2*m : ℕ) : ℝ)⁻¹) := by
  intro P D
  let M := latticeBasis P D N
  let f := M.toEuclideanLin.restrictScalars ℝ
  let b₀ := gaussianCoordinateBasis m
  have hf : Function.Injective f := latticeBasis_realGraph_injective P D N
  let e : ((i : Fin m) × Fin 2) ≃ Fin (2*m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]
    simp [Nat.mul_comm])
  let b := b₀.reindex e
  let G := Matrix.gram ℝ (fun i => f (b i))
  have hG : G.PosDef := Matrix.posDef_gram_of_linearIndependent
    (b.toBasis.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf))
  obtain ⟨w, hw, hshort⟩ := exists_short_int_vec_of_posDef_gram (by omega : 1 ≤ 2*m) G hG
  let v := b.repr.symm (WithLp.toLp 2 (fun i => (w i : ℝ)))
  have hvsum : v = ∑ i, (w i : ℤ) • b i := by
    have h := b.sum_repr_symm (WithLp.toLp 2 (fun i => (w i : ℝ)))
    simpa only [Int.cast_smul_eq_zsmul] using h.symm
  have hvne : v ≠ 0 := by
    intro hv
    apply hw
    have hv' : b.repr v = 0 := by rw [hv, map_zero]
    have H : (WithLp.toLp 2 (fun i => (w i : ℝ)) : EuclideanSpace ℝ (Fin (2*m))) = 0 := by
      simpa only [v, LinearIsometryEquiv.apply_symm_apply] using hv'
    funext i
    have H' : (w i : ℝ) = 0 := congrArg (fun a : EuclideanSpace ℝ (Fin (2*m)) => a i) H
    exact_mod_cast H'
  have hSpan : v ∈ Submodule.span ℤ (Set.range b₀.toBasis) := by
    rw [hvsum]
    refine Submodule.sum_mem _ ?_
    intro i _
    apply Submodule.smul_mem _
    exact Submodule.subset_span ⟨e.symm i, (b₀.reindex_apply e i).symm⟩
  obtain ⟨u, hu⟩ := Set.mem_range.mp ((Set.ext_iff.mp (gaussianCoordinateBasis_intSpan m) v).1 hSpan)
  have hune : u ≠ 0 := by
    intro hu₀
    apply hvne
    rw [← hu, hu₀]
    simp [Pi.zero_def]
  have hlattice : f v = WithLp.toLp 2 (gaussianLatticeVector P D N u) := by
    rw [← hu]
    rfl
  have hdot := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (fun i => f (b i))
    (fun i => (w i : ℝ)) (fun i => (w i : ℝ))
  have hgauss : ‖f v‖^2 = dotProduct (fun i => (w i : ℝ)) (G *ᵥ fun i => (w i : ℝ)) := by
    rw [hvsum, map_sum, ← real_inner_self_eq_norm_sq]
    simp_rw [map_zsmul, Int.cast_smul_eq_zsmul] at *
    simpa only [star_trivial, G] using hdot.symm
  let Pgram := (1 + N^2 • (D * P * D) : Matrix (Fin m) (Fin m) ℂ)
  have hGram : Mᴴ * M = Pgram := complex_lattice_gram A x N hA
  have hPos : 0 ≤ Pgram.det.re := by
    rw [← hGram]
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).det_nonneg).1
  let cell := ZSpan.fundamentalDomain b₀.toBasis
  have hCell : volume cell = 1 := by
    rw [show cell = ZSpan.fundamentalDomain b₀.toBasis by rfl,
      measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀.toBasis volume)]
    exact b₀.volume_parallelepiped
  have hDim : 2 * m = finrank ℝ (EuclideanSpace ℂ (Fin m)) := by
    rw [finrank_real_of_complex]
    simp
  have hJac : μHE[2 * m] (f '' cell) = ENNReal.ofReal f.normDet := by
    rw [hDim, f.euclideanHausdorffMeasure_image_eq_normDet_mul_volume, hCell, mul_one]
  have hVol : μHE[2 * m] (f '' cell) = ENNReal.ofReal Pgram.det.re :=
    gaussian_phase_retrieval_covolume A x N hA
  have hNormDet : f.normDet = Pgram.det.re := by
    have h := congrArg ENNReal.toReal (hJac.symm.trans hVol)
    simpa only [ENNReal.toReal_ofReal (LinearMap.normDet_nonneg f),
      ENNReal.toReal_ofReal hPos] using h
  have hdet : G.det = Pgram.det.re ^ 2 := by
    have H := f.normDet_sq_eq_det_gram b
    change f.normDet ^ 2 = G.det at H
    rw [← H, hNormDet]
  refine ⟨u,hune,?_⟩
  change _ ≤ (2 * m : ℕ) * (Pgram.det.re^2) ^ (((2*m : ℕ) : ℝ)⁻¹)
  rw [← hlattice, hgauss, ← hdet]
  exact hshort

/-- The graph norm separates into the exact horizontal and projected
measurement energy contributions in Theorem 4. -/
theorem gaussian_phase_retrieval_graph_energy {m : ℕ}
    (P D : Matrix (Fin m) (Fin m) ℂ) (N : ℝ) (u : Fin m → GaussianInt) :
    let z := fun i => (u i : ℂ)
    ‖(WithLp.toLp 2 (gaussianLatticeVector P D N u) :
      EuclideanSpace ℂ (Fin m ⊕ Fin m))‖^2 =
      complexEnergy z + N^2 * complexEnergy (P *ᵥ (D *ᵥ z)) := by
  intro z
  rw [EuclideanSpace.norm_sq_eq, gaussianLatticeVector_eq, Fintype.sum_sum_type]
  simp only [complexEnergy, Sum.elim_inl, Sum.elim_inr,
    Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum, z]

/-- The candidate selected by the existing approximate-shortest-vector
contract inherits the two coordinate bounds from any explicit norm witness. -/
theorem gaussian_phase_retrieval_graph_candidate_bounds {m : ℕ}
    (P D : Matrix (Fin m) (Fin m) ℂ) {N : ℝ} (hN : 0 < N)
    (u : Fin m → GaussianInt) {T : ℝ}
    (hT : ‖(WithLp.toLp 2 (gaussianLatticeVector P D N u) :
      EuclideanSpace ℂ (Fin m ⊕ Fin m))‖ ≤ T) :
    let z := fun i => (u i : ℂ)
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin m))‖ ≤ T ∧
      ‖(WithLp.toLp 2 (P *ᵥ (D *ᵥ z)) : EuclideanSpace ℂ (Fin m))‖ ≤ T / N := by
  intro z
  let U : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 z
  let V : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (P *ᵥ (D *ᵥ z))
  have hU : ‖U‖^2 = complexEnergy z := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hV : ‖V‖^2 = complexEnergy (P *ᵥ (D *ᵥ z)) := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hT₀ : 0 ≤ T := (norm_nonneg _).trans hT
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hT 2
  rw [gaussian_phase_retrieval_graph_energy, ← hU, ← hV] at hsq
  refine ⟨(sq_le_sq₀ (norm_nonneg U) hT₀).1 ?_, ?_⟩
  · exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg N) (sq_nonneg _))) hsq
  · apply (le_div_iff₀ hN).2
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg V) hN.le) hT₀).1
    rw [mul_pow, mul_comm (‖V‖ ^ 2)]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) hsq

/-- The measurement lattice has a nonzero vector inside the printed
Minkowski radius on the bounded-amplitude event. -/
theorem gaussian_phase_retrieval_measurement_minkowski {m d : ℕ} (hmd : d < m)
    (A : Matrix (Fin m) (Fin d) ℂ) (x : Fin d → ℂ) (N : ℝ)
    (hA : IsUnit (Aᴴ * A).det)
    (hEnergy : ∑ j, ‖measuredVector A x j‖^2 ≤ 4 * (m : ℝ)) :
    let P := nullProjector A
    let D := magnitudeDiagonal (measuredVector A x)
    ∃ u : Fin m → GaussianInt, u ≠ 0 ∧
      ‖(WithLp.toLp 2 (gaussianLatticeVector P D N u) :
        EuclideanSpace ℂ (Fin m ⊕ Fin m))‖ ≤
        Real.sqrt (2 * (m : ℝ)) *
          (1 + 4 * (m : ℝ) * N^2 / ((m-d : ℕ) : ℝ)) ^ (((m-d : ℕ) : ℝ) / (2 * m)) := by
  intro P D
  let f := (fun u => (WithLp.toLp 2 (gaussianLatticeVector P D N u) :
    EuclideanSpace ℂ (Fin m ⊕ Fin m)))
  let q := (1 + N^2 • (D * P * D) : Matrix (Fin m) (Fin m) ℂ).det.re
  let k := m-d
  let T := 1 + 4 * (m : ℝ) * N^2 / (k : ℝ)
  let r := (2 * (m : ℝ))⁻¹
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hq : 0 ≤ q := by
    dsimp only [q, D, P]
    rw [← complex_lattice_gram A x N hA]
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).det_nonneg).1
  have hqBound : q ≤ T^k := gaussian_phase_retrieval_covolume_le hmd A x N hA hEnergy
  obtain ⟨v, hv, hs⟩ := gaussian_phase_retrieval_minkowski_sq (by omega : 1 ≤ m) A x N hA
  have hs' : ‖f v‖^2 ≤ (2 * (m : ℝ)) * ((q^2)^r) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, f, P, D, q, r] using hs
  have hqPow : q^r ≤ T^((k : ℝ)/(2*m)) := by
    calc
      q^r ≤ (T^k)^r := Real.rpow_le_rpow hq hqBound hr
      _ = T^((k : ℝ)/(2*m)) := by
        rw [div_eq_mul_inv, Real.rpow_mul hT, Real.rpow_natCast]
  have hqSq : (q^2)^r = (q^r)^2 := by
    rw [← Real.rpow_two q, ← Real.rpow_mul hq, mul_comm, Real.rpow_mul hq, Real.rpow_two]
  have hRight : 0 ≤ Real.sqrt (2 * (m : ℝ)) * T^((k : ℝ)/(2*m)) := by positivity
  refine ⟨v,hv,(sq_le_sq₀ (norm_nonneg _) hRight).1 ?_⟩
  change ‖f v‖^2 ≤ (Real.sqrt (2 * (m : ℝ)) * T^((k : ℝ)/(2*m)))^2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hqSq] at hs'
  exact hs'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg hq _) hqPow 2) (by positivity))

/-- On the paper's magnitude-energy event, any candidate satisfying the
approximate-vector contract for the measurement graph lies in the two
radii used by the phase comparison. `B` bounds the aspect ratio `m/(m-d)`. -/
theorem gaussian_phase_retrieval_approximate_graph_radii {m d : ℕ} (hmd : d < m)
    (A : Matrix (Fin m) (Fin d) ℂ) (x : Fin d → ℂ) (N F B : ℝ)
    (hA : IsUnit (Aᴴ * A).det) (hN : 1 ≤ N) (hF : 1 ≤ F) (hB₀ : 0 ≤ B)
    (hB : (m : ℝ) / ((m-d : ℕ) : ℝ) ≤ B)
    (hEnergy : ∑ j, ‖measuredVector A x j‖^2 ≤ 4 * (m : ℝ))
    (u : Fin m → GaussianInt) :
    let P := nullProjector A
    let D := magnitudeDiagonal (measuredVector A x)
    let L (v : Fin m → GaussianInt) : EuclideanSpace ℂ (Fin m ⊕ Fin m) :=
      WithLp.toLp 2 (gaussianLatticeVector P D N v)
    let K := F * Real.sqrt 2 * (1 + 4 * B)
    let H := N ^ (((m-d : ℕ) : ℝ) / (m : ℝ))
    let y := (fun i => (u i : ℂ))
    (∀ v : Fin m → GaussianInt, v ≠ 0 → ‖L u‖ ≤ F * ‖L v‖) →
    ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin m))‖ ≤ K * Real.sqrt m * H ∧
      ‖(WithLp.toLp 2 (P *ᵥ (D *ᵥ y)) : EuclideanSpace ℂ (Fin m))‖ ≤ K * Real.sqrt m * H / N := by
  intro P D L K H y hApprox
  let k := m-d
  let a := (k : ℝ) / (2 * (m : ℝ))
  let T := 1 + 4 * (m : ℝ) * N^2 / (k : ℝ)
  let C := 1 + 4*B
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by dsimp [k]; omega)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := by
    have hkₘ : (k : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m d
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hT : 0 ≤ T := by unfold T; positivity
  have hTle : T ≤ C * N^2 := by
    have hN₂ : 1 ≤ N^2 := by
      simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hN 2
    have hB' : (4 * (m : ℝ) / (k : ℝ)) * N^2 ≤ (4 * B) * N^2 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (sq_nonneg N)
    calc
      T = 1 + (4 * (m : ℝ) / (k : ℝ)) * N^2 := by unfold T; ring
      _ ≤ N^2 + (4 * B) * N^2 := add_le_add hN₂ hB'
      _ = C * N^2 := by unfold C; ring
  have hPower : (N^2)^a = H := by
    rw [← Real.rpow_two N, ← Real.rpow_mul hN₀.le]
    change N^(2*((k : ℝ)/(2*(m : ℝ)))) = N^((k : ℝ)/(m : ℝ))
    congr 1
    ring
  have hTa : T^a ≤ C*H := by
    calc
      T^a ≤ (C*N^2)^a := Real.rpow_le_rpow hT hTle ha₀
      _ = C^a * H := by rw [Real.mul_rpow (zero_le_one.trans hC) (sq_nonneg N), hPower]
      _ ≤ C * H := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC ha₁)
        (Real.rpow_nonneg hN₀.le _)
  obtain ⟨v,hv,hradius⟩ := gaussian_phase_retrieval_measurement_minkowski hmd A x N hA hEnergy
  have hApx : ‖L u‖ ≤ K * Real.sqrt m * H := by
    calc
      ‖L u‖ ≤ F * ‖L v‖ := hApprox v hv
      _ ≤ F * (Real.sqrt (2*(m : ℝ)) * T^a) := by
        exact mul_le_mul_of_nonneg_left hradius (zero_le_one.trans hF)
      _ ≤ F * (Real.sqrt (2*(m : ℝ)) * (C*H)) := by gcongr
      _ = K * Real.sqrt m * H := by rw [Real.sqrt_mul (by norm_num)]; unfold K C; ring
  exact gaussian_phase_retrieval_graph_candidate_bounds P D hN₀ u hApx

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
