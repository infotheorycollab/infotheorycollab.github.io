import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Segre
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem222Elim

/-!
# Theorem 2(c): geometric characterization of the uniform threshold, and Corollary 1

`geomThreshold K p₁ p₂ p₃` is the least `dim span(Z)` over sets `Z` of pairs of nonzero factor
matrices whose vanishing ideal is prime (irreducible Zariski closure) and with `𝒲 ⊆ span(Z)`.

* `optThreshold_le_geomThreshold` (every field): `K* ≤ geomThreshold`.
* `geomThreshold_le_optThreshold` (algebraically closed, cited Segre component bound).
* `theorem_2c_geometric_characterization`: equality over algebraically closed fields.
* `cor_1_geom_222` (every field): every such `Z` for `(2,2,2)` has `dim span(Z) ≥ 9`;
  `cor_1_geomThreshold_222`: over algebraically closed fields the minimum is `9`.
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open MvPolynomial Module

section Geometric

/-- `Z` is a set of pairs of nonzero factor matrices with prime vanishing ideal and
`𝒲 ⊆ span(Z)`. -/
def IsAdmissibleSet (K : Type*) [Field K] (p1 p2 p3 : ℕ) (Z : Set (PtIdx p1 p2 p3 → K)) :
    Prop :=
  (vanishingIdeal K Z).IsPrime ∧ (∀ z ∈ Z, z ∘ Sum.inl ≠ 0 ∧ z ∘ Sum.inr ≠ 0) ∧
    targetSubspace K p1 p2 p3 ≤ spanZ Z

/-- The geometric threshold `min {dim span(Z) : Z admissible}` (`⊤` if there is none). -/
noncomputable def geomThreshold (K : Type*) [Field K] (p1 p2 p3 : ℕ) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ Z, IsAdmissibleSet K p1 p2 p3 Z ∧ (finrank K (spanZ Z) : ℕ∞) = d}

variable {K : Type*} [Field K] {p1 p2 p3 : ℕ}

/-- Every admissible `Z` yields schemes of threshold `dim span(Z)` for all `N ≥ dim span(Z)`. -/
theorem optThreshold_le_of_admissible (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
    {Z : Set (PtIdx p1 p2 p3 → K)} (hZ : IsAdmissibleSet K p1 p2 p3 Z) :
    optThreshold K p1 p2 p3 ≤ finrank K (spanZ Z) := by
  have hpos : 1 ≤ finrank K (spanZ Z) := by
    have h := Submodule.finrank_mono hZ.2.2
    rw [finrank_targetSubspace hp2] at h
    have : 0 < p1 * p3 := Nat.mul_pos hp1 hp3
    omega
  exact optThreshold_le_of_forall hpos fun N hN => exists_generic_scheme Z hZ.1 hZ.2.2 le_rfl hN

/-- **Theorem 2(c), upper half (every field).** `K*_F(p₁,p₂,p₃) ≤ geomThreshold`. -/
theorem optThreshold_le_geomThreshold (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) :
    optThreshold K p1 p2 p3 ≤ geomThreshold K p1 p2 p3 := by
  apply le_sInf
  rintro d ⟨Z, hZ, rfl⟩
  exact optThreshold_le_of_admissible hp1 hp2 hp3 hZ

/-- **Theorem 2(c), lower half (algebraically closed fields).** -/
theorem geomThreshold_le_optThreshold [IsAlgClosed K] (hB : SegreLinearSectionComponents K)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) :
    geomThreshold K p1 p2 p3 ≤ optThreshold K p1 p2 p3 := by
  apply le_sInf
  rintro k ⟨k0, -, rfl, hk⟩
  have hΔ := segreDegree_pos (m := p1 * p2) (n := p2 * p3) (Nat.mul_pos hp1 hp2)
    (Nat.mul_pos hp2 hp3)
  set N0 := (k0 - 1) * segreDegree (p1 * p2) (p2 * p3) + 1
  have hkN0 : k0 ≤ N0 := by
    have : (k0 - 1) * 1 ≤ (k0 - 1) * segreDegree (p1 * p2) (p2 * p3) :=
      Nat.mul_le_mul_left _ hΔ
    omega
  have hlt : optThresholdFinite K p1 p2 p3 N0 < ((k0 + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt (hk N0 hkN0) (by exact_mod_cast Nat.lt_succ_self k0)
  rw [optThresholdFinite, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨K', rfl, S, hS⟩, hK'lt⟩ := hlt
  have hK'k : K' ≤ k0 := Nat.lt_succ_iff.mp (by exact_mod_cast hK'lt)
  have hSk : S.HasRecoveryThreshold k0 := hS.mono_K hK'k hkN0
  obtain ⟨Z, hZ, hsub, hW, hdim⟩ := exists_component hB hp1 hp2 hp3 S hSk le_rfl
  have hadm : IsAdmissibleSet K p1 p2 p3 Z :=
    ⟨hZ, fun z hz => ⟨(hsub hz).1, (hsub hz).2.1⟩, hW⟩
  have hmem : (finrank K (spanZ Z) : ℕ∞) ∈
      {d : ℕ∞ | ∃ Z, IsAdmissibleSet K p1 p2 p3 Z ∧ (finrank K (spanZ Z) : ℕ∞) = d} :=
    ⟨Z, hadm, rfl⟩
  have h1 : geomThreshold K p1 p2 p3 ≤ finrank K (spanZ Z) := sInf_le hmem
  exact h1.trans (by exact_mod_cast hdim)

/-- **Theorem 2(c) (geometric characterization).** Over an algebraically closed field,
`K*_K(p₁,p₂,p₃) = min {dim span(Z) : Z admissible}`. -/
theorem theorem_2c_geometric_characterization [IsAlgClosed K]
    (hB : SegreLinearSectionComponents K) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) :
    optThreshold K p1 p2 p3 = geomThreshold K p1 p2 p3 :=
  le_antisymm (optThreshold_le_geomThreshold hp1 hp2 hp3)
    (geomThreshold_le_optThreshold hB hp1 hp2 hp3)

/-- **Corollary 1 (every field).**  For `(2,2,2)`, every set `Z` of factor pairs whose vanishing
ideal is prime and whose rank-1 tensors span a space containing `𝒲` has `dim span(Z) ≥ 9`. -/
theorem cor_1_geom_222 {Z : Set (PtIdx 2 2 2 → K)} (hZ : (vanishingIdeal K Z).IsPrime)
    (hW : targetSubspace K 2 2 2 ≤ spanZ Z) :
    9 ≤ finrank K (spanZ Z) := by
  by_contra h
  obtain ⟨S, hS⟩ := exists_generic_scheme Z hZ hW (k := finrank K (spanZ Z)) le_rfl
    (N := 127) (by omega)
  exact theorem_1_no_scheme_222_le8 le_rfl (by omega) S hS

/-- **Corollary 1 (exact minimum).**  Over an algebraically closed field the minimum is `9`. -/
theorem cor_1_geomThreshold_222 [IsAlgClosed K] (hB : SegreLinearSectionComponents K) :
    geomThreshold K 2 2 2 = 9 := by
  rw [← theorem_2c_geometric_characterization hB (by norm_num) (by norm_num) (by norm_num)]
  exact theorem_1_kstar_222

end Geometric

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
