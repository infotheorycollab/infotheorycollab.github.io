module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.PhysicalReduction
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.CodeEnumerators
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.MidPhaseCases
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.AsymptoticTransfer
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Data.ENNReal.Inv
public import Mathlib.Data.ENNReal.Real

/-!
# Theorems 2 and 4 and their corollaries for codes on `n` qubits

States the blocklength results for the minimum blocklengths of Section I, which range over PI
codes defined by the Knill--Laflamme conditions (`IsPICode`) and over transversal gates `U^{⊗n}`
(`ImplementsPhaseGate`).

* `thm_small_d_part1`, `thm_small_d_part2`: Theorem 4, except the value `21` at `d = 5`, `m = 2`,
  whose lower bound and code are rational certificates.
* `thm_asymptotic_cPI`, `cor_phase_asymp_cPI`: Theorem 2 and Corollary 1 as `liminf` bounds. They
  take the cited spherical-tensor basis of Section II (`SphericalTensorTheory`) and the interval
  certificates of Lemma 1, Items 2--4 (`CertDualBoxes`).
-/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Filter
open scoped ENNReal

/-! ### Theorem 4 and Corollary 2 -/

/-- **Theorem 4, `d = 3`.** -/
theorem thm_small_d_part1 :
    nMinTransversal 3 2 = 9 ∧ nMinTransversal 3 3 = 13 ∧
      ∀ m, 4 ≤ m → nMinTransversal 3 m = 2 * m + pOdd m := by
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · rw [nMinTransversal_eq (by norm_num), thm_small_d_d3_m2]
  · rw [nMinTransversal_eq (by norm_num), thm_small_d_d3_m3]
  · rw [nMinTransversal_eq (by omega), thm_small_d_d3_ge4 hm]

/-- **Theorem 4, `d = 5`:** the exact values for all `m ≥ 3`. -/
theorem thm_small_d_part2 :
    nMinTransversal 5 3 = 25 ∧ nMinTransversal 5 4 = 27 ∧ nMinTransversal 5 5 = 33 ∧
      ∀ m, 6 ≤ m → nMinTransversal 5 m = 4 * m + j5 m := by
  refine ⟨?_, ?_, ?_, fun m hm => ?_⟩
  · rw [nMinTransversal_eq (by norm_num), thm_small_d_d5_m3]
  · rw [nMinTransversal_eq (by norm_num), thm_small_d_d5_m4]
  · rw [nMinTransversal_eq (by norm_num), thm_small_d_d5_m5]
  · rw [nMinTransversal_eq (by omega), thm_small_d_d5_ge6 hm]

/-- **Corollary 2, `d = 3`** (the value `n_min(2, 3) = 7` in Part 3 is cited). -/
theorem cor_phase_conseq_physical_d3 :
    (∀ r : ℕ, 2 ≤ r → nMinTransversal 3 (2 ^ r) = 2 ^ (r + 1) + 3) ∧
    nMinTransversal 3 2 = 9 ∧ nMinTransversal 3 4 = 11 ∧ nMinTransversal 3 3 = 13 ∧
    nMinTransversal 3 8 = 19 ∧ nMinTransversal 3 4 < nMinTransversal 3 3 ∧
    7 < nMinTransversal 3 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cor_phase_conseq_d3
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [nMinTransversal_eq h, h1 r hr]
  all_goals simpa only [nMinTransversal_eq (show 2 ≤ 2 by norm_num),
    nMinTransversal_eq (show 2 ≤ 3 by norm_num), nMinTransversal_eq (show 2 ≤ 4 by norm_num),
    nMinTransversal_eq (show 2 ≤ 8 by norm_num)]

/-- **Corollary 2, `d = 5`**, except the value `21` at `m = 2`. -/
theorem cor_phase_conseq_physical_d5 :
    (∀ r : ℕ, 3 ≤ r → nMinTransversal 5 (2 ^ r) = 2 ^ (r + 2) + 5) ∧
    nMinTransversal 5 4 = 27 ∧ nMinTransversal 5 8 = 37 ∧ nMinTransversal 5 6 = 29 ∧
    nMinTransversal 5 5 = 33 ∧ nMinTransversal 5 6 < nMinTransversal 5 5 := by
  obtain ⟨h1, h2, h3, _⟩ := cor_phase_conseq_d5_ge6
  have h6 : nMinTransversal 5 6 = 29 := by rw [nMinTransversal_eq (by norm_num), h2]
  have h5 : nMinTransversal 5 5 = 33 := thm_small_d_part2.2.2.1
  refine ⟨fun r hr => ?_, thm_small_d_part2.2.1, ?_, h6, h5, by rw [h5, h6]; norm_num⟩
  · have h : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [nMinTransversal_eq h, h1 r hr]
  · rw [nMinTransversal_eq (by norm_num), h3]

/-! ### Theorem 2 and Corollary 1 -/

lemma IsPICode.mono {n K d d' : ℕ} {Q : Matrix (Qubits n) (Qubits n) ℂ} (h : IsPICode n K d Q)
    (hd : d' ≤ d) : IsPICode n K d' Q :=
  ⟨h.hermitian, h.idempotent, h.dimension, h.symmetric,
    fun P hP => h.knill_laflamme P (lt_of_lt_of_le hP hd)⟩

/-- Every PI code of dimension `K ≥ 2` has enumerators satisfying the Racah--MacWilliams
identity, given the cited spherical-tensor basis. -/
lemma enumerators_of_code (hrep : SphericalTensorTheory) {n K d : ℕ} (hK : 2 ≤ K)
    (h : HasPICode n K d) :
    Nonempty (SphericalTensorSystem n) ∧
    ∃ z : Enumerators n d (K : ℝ),
      ∀ L : Fin (n + 1), z.B L = (K : ℝ) * ∑ L' : Fin (n + 1), racahC n L L' * z.A L' := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨S, hV⟩ := hrep n (hQ.one_le_length hK)
  obtain ⟨z, _, _, hz⟩ := hQ.enumerators S hV (by omega)
  exact ⟨⟨S⟩, z, hz⟩

/-- A PI `((n, K, d))` code with `K ≥ 2` has `d ≤ n`. -/
lemma distance_le_length (hrep : SphericalTensorTheory) {n K d : ℕ} (hK : 2 ≤ K)
    (h : HasPICode n K d) : d ≤ n := by
  obtain ⟨_, z, _⟩ := enumerators_of_code hrep hK h
  exact enumerators_d_le_n (by exact_mod_cast hK) z

/-- Minimum blocklength over a family of codes, `∞` if there is none. -/
def minLength (C : ℕ → Prop) : ℝ≥0∞ := ⨅ n : ℕ, ⨅ _ : C n, (n : ℝ≥0∞)

/-- `c_PI(K) = liminf_{t → ∞} n_min^PI(K, 2t + 1) / t²` (`eq:cPI_def`). -/
def cPI (K : ℕ) : ℝ≥0∞ :=
  liminf (fun t : ℕ => minLength (fun n => HasPICode n K (2 * t + 1)) / (t : ℝ≥0∞) ^ 2) atTop

/-- `c_PI(2; m) = liminf_{t → ∞} n_min^PI(2t + 1; m) / t²` (`eq:cPI_def`). -/
def cPIPhase (m : ℕ) : ℝ≥0∞ :=
  liminf (fun t : ℕ => minLength (fun n => HasTransversalPICode n (2 * t + 1) m) /
    (t : ℝ≥0∞) ^ 2) atTop

private lemma le_liminf_minLength {C : ℕ → ℕ → Prop} {c : ℝ}
    (h : ∀ r : ℝ, r < c → ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ n, C t n → r * (t : ℝ) ^ 2 < n) :
    ENNReal.ofReal c ≤ liminf (fun t : ℕ => minLength (C t) / (t : ℝ≥0∞) ^ 2) atTop := by
  refine le_of_forall_lt fun q hq => ?_
  obtain ⟨q', hqq', hq'⟩ := exists_between hq
  refine lt_of_lt_of_le hqq' (le_liminf_of_le (by isBoundedDefault) ?_)
  have hfin : q' ≠ ∞ := ne_top_of_lt hq'
  have hlt : q'.toReal < c := by
    have hc : 0 < c := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hq')
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hq'
  obtain ⟨t₀, ht₀⟩ := h q'.toReal hlt
  filter_upwards [eventually_ge_atTop (max t₀ 1)] with t ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have htpos : (t : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : t ≠ 0))
  have httop : (t : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top t)
  rw [ENNReal.le_div_iff_mul_le (Or.inl htpos) (Or.inl httop)]
  refine le_iInf fun n => le_iInf fun hn => ?_
  have h1 := (ht₀ t ((le_max_left _ _).trans ht) n hn).le
  have h2 := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_pow
    (Nat.cast_nonneg t), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h2
  exact h2

private lemma asymptotic_eventually (hrep : SphericalTensorTheory) (hcert : CertDualBoxes HCont hCont)
    {K : ℕ} (hK : 2 ≤ K) : ∀ r : ℝ, r < Cstar * K →
      ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ n, HasPICode n K (2 * t + 1) → r * (t : ℝ) ^ 2 < n := by
  intro r hr
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h := thm_asymptotic (fun n K d => 2 ≤ K ∧ HasPICode n K d)
    (fun {n K d} _ h => distance_le_length hrep h.1 h.2)
    (fun {n K d d'} hd h => ⟨h.1, h.2.imp fun Q hQ => hQ.mono hd⟩)
    (fun {n K d} h => enumerators_of_code hrep h.1 h.2) hK hcert (r / K) ((div_lt_iff₀ hKpos).mpr hr)
  obtain ⟨t₀, ht₀⟩ := h
  refine ⟨t₀, fun t ht n hn => ?_⟩
  have h1 := ht₀ t ht n ⟨hK, hn⟩
  rwa [div_mul_cancel₀ _ hKpos.ne'] at h1

/-- **Theorem 2.** For every `K ≥ 2`, `c_PI(K) ≥ C_* K` with `C_* > 1.0912376`, given the cited
spherical-tensor basis and the interval certificates of Lemma 1, Items 2--4. -/
theorem thm_asymptotic_cPI (hrep : SphericalTensorTheory) (hcert : CertDualBoxes HCont hCont)
    {K : ℕ} (hK : 2 ≤ K) :
    (1.0912376 : ℝ) < Cstar ∧ ENNReal.ofReal (Cstar * K) ≤ cPI K :=
  ⟨lem_cert_dual_item1.2.2.2.2.1, le_liminf_minLength (asymptotic_eventually hrep hcert hK)⟩

/-- **Corollary 1.** For every `m ≥ 2`, `c_PI(2; m) ≥ c_PI(2) ≥ 2 C_* > 2.1824752`. -/
theorem cor_phase_asymp_cPI (hrep : SphericalTensorTheory) (hcert : CertDualBoxes HCont hCont)
    (m : ℕ) :
    (2.1824752 : ℝ) < 2 * Cstar ∧ ENNReal.ofReal (2 * Cstar) ≤ cPI 2 ∧ cPI 2 ≤ cPIPhase m := by
  refine ⟨lem_cert_dual_item1.2.2.2.2.2.2, ?_, ?_⟩
  · have h := (thm_asymptotic_cPI hrep hcert (le_refl 2)).2
    rwa [show Cstar * ((2 : ℕ) : ℝ) = 2 * Cstar by push_cast; ring] at h
  · refine liminf_le_liminf (Eventually.of_forall fun t => ?_)
    refine ENNReal.div_le_div_right (le_iInf fun n => le_iInf fun hn => ?_) _
    obtain ⟨Q, hQ, _⟩ := hn
    exact iInf_le_of_le n (iInf_le_of_le ⟨Q, hQ⟩ le_rfl)

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
