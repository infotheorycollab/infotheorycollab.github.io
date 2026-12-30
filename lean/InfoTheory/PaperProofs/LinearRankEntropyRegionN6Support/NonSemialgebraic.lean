import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Inclusion
import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Cyclic
import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Semialgebraic
import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Extension

/-!
# The sharp unit-defect dimension and Theorem 3
-/

open Module Filter Topology

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

/-- The points `p_m` of the face: exact arrangements over every field in `Φ`. -/
theorem exists_pm {Φ : FieldClass.{u}} {K : Type u} [Field K] (hK : Φ K) {m : ℕ} (hm : 1 ≤ m) :
    ∃ h ∈ face10 Φ, IsRankVector Φ 10 h ∧ fD h = 2 ^ (m + 1) - 2 ∧ fP h = 2 ^ m - 1 ∧ fS h = m ∧
      fa h = 0 ∧ fv h = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cyc_values K m hm
  obtain ⟨k1, k2, k3, k4, k5⟩ := (cyc K m).point_values
  exact ⟨(cyc K m).point, (cyc K m).point_mem_face hK (cyc_defB K m) h5 h7,
    (cyc K m).point_isRankVector hK, k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4,
    k5.trans h6⟩

/-- **The sharp unit-defect dimension.** On the slice `a = 0`, `v = 1`, `S = m` of the face the
minimum of `D` is `2^{m+1} - 2`, and over every field in `Φ` it is attained by an exact
finite-dimensional arrangement. -/
theorem sharp_dimension {Φ : FieldClass.{u}} (hΦ : Φ.Nonempty) {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {D : ℝ | ∃ h ∈ face10 Φ, fD h = D ∧ fS h = m ∧ fa h = 0 ∧ fv h = 1}
      (2 ^ (m + 1) - 2) := by
  constructor
  · obtain ⟨K, _, hK⟩ := hΦ
    obtain ⟨h, hh, -, h1, -, h3, h4, h5⟩ := exists_pm hK hm
    exact ⟨h, hh, h1, h3, h4, h5⟩
  · rintro D ⟨h, hh, rfl, h2, h3, h4⟩
    obtain ⟨i1, -, -, -, -, i6⟩ := face_ineqs hh
    have := i6 m
    rw [h2, h3, h4] at this
    unfold Bl at this
    rw [pow_succ]
    nlinarith

/-! ### Non-semialgebraicity -/

/-- The equations cutting the slice `a = 0`, `v = 1` of the face out of the closed cone. -/
def sliceEqs : List ((RankSpace 10 →ₗ[ℝ] ℝ) × ℝ) :=
  [(deltaF, 0), (etaF, 0), (thetaF, 0), (r1, 0), (r2, 0), (r3, 0), (r4, 0), (fc, 0), (fe, 0),
    (fa, 0), (fv, 1)]

theorem isSemialgebraic_list {S : Set (RankSpace 10)} (hS : IsSemialgebraic S)
    (l : List ((RankSpace 10 →ₗ[ℝ] ℝ) × ℝ)) :
    IsSemialgebraic {h | h ∈ S ∧ ∀ e ∈ l, e.1 h = e.2} := by
  induction l with
  | nil => simpa using hS
  | cons a l ih =>
    convert (isSemialgebraic_linear_eq a.1 a.2).inter ih using 1
    ext h; simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, Set.mem_inter_iff]
    tauto

theorem mem_slice {Φ : FieldClass.{u}} {h : RankSpace 10} :
    (h ∈ closedRankCone Φ 10 ∧ ∀ e ∈ sliceEqs, e.1 h = e.2) ↔
      h ∈ face10 Φ ∧ fa h = 0 ∧ fv h = 1 := by
  simp only [sliceEqs, List.mem_cons, forall_eq_or_imp, face10, faceFmt, Set.mem_ofPred_eq,
    List.not_mem_nil, false_implies, implies_true, and_true]
  tauto

/-- The projection `h ↦ (D + 2v, S)`. -/
def projDS : RankSpace 10 →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![fD + (2 : ℝ) • fv, fS]

theorem closedRankCone_ten_not_semialgebraic (hTS : TarskiSeidenberg) {Φ : FieldClass.{u}}
    (hΦ : Φ.Nonempty) : ¬ IsSemialgebraic (closedRankCone Φ 10) := by
  intro hC
  have hQ := (isSemialgebraic_list hC sliceEqs).image_linear hTS projDS
  have hp (h : RankSpace 10) : projDS h = ![fD h + 2 * fv h, fS h] := by
    funext i; fin_cases i <;> rfl
  obtain ⟨K, _, hK⟩ := hΦ
  obtain ⟨m, hm1, hm2⟩ := (hQ.eventually_iff.and (eventually_ge_atTop 1)).exists
  have h1 : testPt 1 m ∈ projDS '' {h | h ∈ closedRankCone Φ 10 ∧ ∀ e ∈ sliceEqs, e.1 h = e.2} := by
    obtain ⟨h, hh, -, h1, -, h3, h4, h5⟩ := exists_pm (Φ := Φ) hK hm2
    refine ⟨h, mem_slice.2 ⟨hh, h4, h5⟩, ?_⟩
    rw [hp, h1, h3, h5, testPt]
    norm_num
  obtain ⟨h, hh, he⟩ := hm1.1 h1
  obtain ⟨hf, h4, h5⟩ := mem_slice.1 hh
  rw [hp, testPt] at he
  have e0 : fD h + 2 * fv h = 2 ^ (m + 1) := congrFun he 0
  have e1 : fS h = ((2 * m : ℕ) : ℝ) := congrFun he 1
  obtain ⟨i1, -, -, -, -, i6⟩ := face_ineqs hf
  have i7 := i6 m
  rw [e1, h4, h5] at i7
  rw [h5, pow_succ] at e0
  unfold Bl at i7
  push_cast at i7
  have h6 : (1 : ℝ) ≤ m := by exact_mod_cast hm2
  have h7 : (0 : ℝ) < 2 ^ m := by positivity
  nlinarith

/-! ### Non-polyhedrality, without the cited theorem -/

/-- A polyhedron: the solution set of finitely many linear inequalities. -/
def IsPolyhedron {n : ℕ} (C : Set (RankSpace n)) : Prop :=
  ∃ (s : ℕ) (ℓ : Fin s → RankSpace n →ₗ[ℝ] ℝ) (b : Fin s → ℝ), C = {h | ∀ i, b i ≤ ℓ i h}

theorem closedRankCone_ten_not_polyhedron {Φ : FieldClass.{u}} (hΦ : Φ.Nonempty) :
    ¬ IsPolyhedron (closedRankCone Φ 10) := by
  rintro ⟨s, ℓ, b, hC⟩
  have hb (i : Fin s) : b i ≤ 0 := by
    have := zero_mem_closedRankCone Φ 10
    rw [hC] at this; simpa using this i
  -- each defining functional is nonnegative on the cone
  have hℓ {x : RankSpace 10} (hx : x ∈ closedRankCone Φ 10) (i : Fin s) : 0 ≤ ℓ i x := by
    by_contra hneg
    push Not at hneg
    have hc : 0 ≤ (b i - 1) / ℓ i x := div_nonneg_of_nonpos (by linarith [hb i]) hneg.le
    have := smul_mem_closedRankCone hc hx
    rw [hC] at this
    have h1 := this i
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h1
    linarith
  obtain ⟨K, _, hK⟩ := hΦ
  choose p hp hp1 hp2 hp3 hp4 hp5 hp6 using fun j : ℕ =>
    exists_pm (Φ := Φ) hK (show 1 ≤ 2 * j + 1 by omega)
  -- two of the points have the same active constraints
  obtain ⟨j, j', hne, hact⟩ := Finite.exists_ne_map_eq_of_infinite
    fun j : ℕ => Finset.univ.filter fun i => ℓ i (p j) = 0
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ ℓ i (p j - ε • p j') := by
    refine eventually_all.2 fun i => ?_
    by_cases h0 : ℓ i (p j) = 0
    · have h1 : i ∈ Finset.univ.filter fun i => ℓ i (p j) = 0 := by simp [h0]
      have h2 : ℓ i (p j') = 0 := by
        have : i ∈ Finset.univ.filter fun i => ℓ i (p j') = 0 := by
          have h3 := congrArg (fun s => i ∈ s) hact
          exact h3.mp h1
        simpa using this
      exact Eventually.of_forall fun ε => by simp [h0, h2]
    · have h1 : 0 < ℓ i (p j) := lt_of_le_of_ne (hℓ (hp j).1.1 i) (Ne.symm h0)
      have h2 : Tendsto (fun ε : ℝ => ℓ i (p j) - ε * ℓ i (p j')) (𝓝[>] 0) (𝓝 (ℓ i (p j))) := by
        have : Tendsto (fun ε : ℝ => ℓ i (p j) - ε * ℓ i (p j')) (𝓝 0)
            (𝓝 (ℓ i (p j) - 0 * ℓ i (p j'))) :=
          tendsto_const_nhds.sub (tendsto_id.mul_const _)
        rw [zero_mul, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [h2.eventually_const_lt h1] with ε hε
      rw [map_sub, map_smul, smul_eq_mul]; exact hε.le
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have hx : p j - ε • p j' ∈ closedRankCone Φ 10 := by
    rw [hC]; exact fun i => (hb i).trans (hε i)
  have hxf : p j - ε • p j' ∈ face10 Φ := by
    obtain ⟨⟨h0, h1, h2, h3⟩, a1, a2, a3, a4, a5, a6⟩ := hp j
    obtain ⟨⟨k0, k1, k2, k3⟩, b1, b2, b3, b4, b5, b6⟩ := hp j'
    exact ⟨⟨hx, by simp [*], by simp [*], by simp [*]⟩, by simp [*], by simp [*], by simp [*],
      by simp [*], by simp [*], by simp [*]⟩
  obtain ⟨-, -, -, -, -, i6⟩ := face_ineqs hxf
  have i7 := i6 (2 * j + 1)
  simp only [map_sub, map_smul, smul_eq_mul, hp3, hp4, hp5, hp6, Bl] at i7
  -- `2^{m'} > 2^m (m' - m + 1)` when `|m' - m| ≥ 2`
  have key : (0 : ℝ) < 2 ^ (2 * j' + 1) - 2 ^ (2 * j + 1) * ((2 * j' : ℝ) - 2 * j + 1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨d, rfl⟩ : ∃ d, j' = j + (d + 1) := ⟨j' - j - 1, by omega⟩
      have h1 : (2 : ℝ) ^ (2 * (j + (d + 1)) + 1) = 2 ^ (2 * j + 1) * (4 * 4 ^ d) := by
        rw [show 2 * (j + (d + 1)) + 1 = (2 * j + 1) + 2 * (d + 1) by ring, pow_add, pow_mul]
        norm_num [pow_succ]; ring
      have h2 : (1 : ℝ) + d * 3 ≤ 4 ^ d := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) d
        norm_num at this; linarith
      have h3 : (0 : ℝ) < 2 ^ (2 * j + 1) := by positivity
      rw [h1, ← mul_sub]
      refine mul_pos h3 ?_
      push_cast
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    · have h1 : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
      have h2 : (0 : ℝ) < 2 ^ (2 * j' + 1) := by positivity
      have h3 : (0 : ℝ) < 2 ^ (2 * j + 1) := by positivity
      have : 2 ^ (2 * j + 1) * ((2 * j' : ℝ) - 2 * j + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h3.le (by linarith)
      linarith
  have := mul_pos hε0 key
  push_cast at i7
  nlinarith

/-! ### All `n ≥ 10` -/

theorem isSemialgebraic_ten_of_ge {Φ : FieldClass.{u}} {n : ℕ} (hn : 10 ≤ n)
    (h : IsSemialgebraic (closedRankCone Φ n)) : IsSemialgebraic (closedRankCone Φ 10) := by
  have := h.preimage fun S : Finset (Fin n) =>
    (MvPolynomial.X (Finset.univ.filter fun i => Fin.castLE hn i ∈ S) :
      MvPolynomial (Finset (Fin 10)) ℝ)
  convert this using 1
  ext x
  simp only [MvPolynomial.eval_X, Set.mem_ofPred_eq]
  exact (zeroExt_mem_closed_iff hn).symm

theorem isPolyhedron_ten_of_ge {Φ : FieldClass.{u}} {n : ℕ} (hn : 10 ≤ n)
    (h : IsPolyhedron (closedRankCone Φ n)) : IsPolyhedron (closedRankCone Φ 10) := by
  obtain ⟨s, ℓ, b, hC⟩ := h
  refine ⟨s, fun i => ℓ i ∘ₗ zeroExt hn, b, ?_⟩
  ext x
  rw [← zeroExt_mem_closed_iff hn, hC]; rfl

/-- **Theorem 3, first part** (given Tarski--Seidenberg). For every nonempty collection of fields
and every `n ≥ 10` the closed linear rank cone is not semialgebraic. -/
theorem closedRankCone_not_semialgebraic (hTS : TarskiSeidenberg) {Φ : FieldClass.{u}}
    (hΦ : Φ.Nonempty) {n : ℕ} (hn : 10 ≤ n) : ¬ IsSemialgebraic (closedRankCone Φ n) :=
  fun h => closedRankCone_ten_not_semialgebraic hTS hΦ (isSemialgebraic_ten_of_ge hn h)

/-- **Theorem 3, second part** (no hypothesis). For every nonempty collection of fields and every
`n ≥ 10` the closed linear rank cone is not polyhedral. -/
theorem closedRankCone_not_polyhedron {Φ : FieldClass.{u}} (hΦ : Φ.Nonempty) {n : ℕ}
    (hn : 10 ≤ n) : ¬ IsPolyhedron (closedRankCone Φ n) :=
  fun h => closedRankCone_ten_not_polyhedron hΦ (isPolyhedron_ten_of_ge hn h)

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
