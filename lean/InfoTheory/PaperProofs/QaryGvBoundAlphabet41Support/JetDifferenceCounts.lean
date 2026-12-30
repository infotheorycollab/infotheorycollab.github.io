import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.DivisorSeries
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.PrincipalDivisorProfiles
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.BucketLaw

open Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The exact coefficients obtained by excluding every rational place whose
truncated vanishing order is less than two. -/
noncomputable def residualDivisorCount {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (degree : (Place →₀ ℕ) →+ ℕ)
    (v : Fin n → ℕ) (j : ℕ) : ℕ :=
  Nat.card {D : Place →₀ ℕ // degree D = j ∧ ∀ i, v i < 2 → D (place i) = 0}

/-- The zero divisor contributes one to the zeta value. -/
theorem effectiveDivisorZeta_one_le {Place : Type*}
    (degree : (Place →₀ ℕ) →+ ℕ) {Z z : ℝ} (hz : 0 ≤ z)
    (hZ : HasSum (fun D : Place →₀ ℕ => z ^ degree D) Z) : 1 ≤ Z := by
  have h := hZ.summable.le_tsum 0 (fun D _ => pow_nonneg hz (degree D))
  rw [hZ.tsum_eq, map_zero, pow_zero] at h
  exact h

/-- The residual counts used in the finite divisor-class average are the
coefficients of the zeta series with the unsaturated rational places removed. -/
theorem hasSum_residualDivisorCount {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i a, degree (Finsupp.single (place i) a) = a)
    [∀ j, Finite {D : Place →₀ ℕ // degree D = j}]
    (v : Fin n → ℕ) (hv : ∀ i, v i ≤ 2) {Z z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1)
    (hZ : HasSum (fun D : Place →₀ ℕ => z ^ degree D) Z) :
    HasSum (fun j : ℕ => (residualDivisorCount place degree v j : ℝ) * z ^ j)
      (Z * (1 - z) ^ (n - (univ.filter (fun i => v i = 2)).card)) :=
  hasSum_divisorCounts_forProfile place degree hplace v hv hz hz₁ hZ

private theorem truncatedValuation_eq_iff {v w : ℕ} (hv : v ≤ 2) :
    min 2 w = v ↔ v ≤ w ∧ (v < 2 → w = v) := by
  omega

/-- The divisor condition for a jet profile follows from the description of
nonzero Riemann–Roch functions and the pointwise truncated vanishing orders. -/
theorem jetProfile_iff_effectiveDivisor {K G D Class Place : Type*}
    [AddGroup K] [DecidableEq K] [Group G] [Group D] {n m : ℕ}
    (place : Fin n ↪ Place) (degree : (Place →₀ ℕ) →+ ℕ)
    (F : Class → Type*) [∀ c, Zero (F c)] (ev : ∀ c, F c → Fin n → K × K)
    (embed : ∀ c, {f : F c // f ≠ 0} ↪ G)
    (principal : G →* D) (representative : Class → D)
    (signed : (Place →₀ ℕ) ↪ D)
    (hEffective : ∀ c u, (∃ f : {f : F c // f ≠ 0}, embed c f = u) ↔
      ∃ A : {A : Place →₀ ℕ // degree A = m},
        principal u * representative c = signed A.1)
    (hLocal : ∀ c (f : {f : F c // f ≠ 0}) (A : {A : Place →₀ ℕ // degree A = m}),
      principal (embed c f) * representative c = signed A.1 →
      ∀ i, prefixLengthTwo (ev c f.1 i) 0 = min 2 (A.1 (place i)))
    (v : Fin n → ℕ) (hv : ∀ i, v i ≤ 2) (c : Class) (u : G) :
    (∃ f : {f : F c // f ≠ 0 ∧ ∀ i, prefixLengthTwo (ev c f i) 0 = v i},
      embed c ⟨f.1, f.2.1⟩ = u) ↔
    ∃ A : {A : Place →₀ ℕ // degree A = m ∧
      (∀ i, v i ≤ A (place i)) ∧ (∀ i, v i < 2 → A (place i) = v i)},
      principal u * representative c = signed A.1 := by
  constructor
  · rintro ⟨f, hf⟩
    let nonzero : {f : F c // f ≠ 0} := ⟨f.1, f.2.1⟩
    obtain ⟨A, hA⟩ := (hEffective c u).mp ⟨nonzero, hf⟩
    have hcoeff (i : Fin n) : min 2 (A.1 (place i)) = v i :=
      (hLocal c nonzero A (by rw [show embed c nonzero = u from hf]; exact hA) i).symm.trans
        (f.2.2 i)
    exact ⟨⟨A.1, A.2, fun i => ((truncatedValuation_eq_iff (hv i)).mp (hcoeff i)).1,
      fun i => ((truncatedValuation_eq_iff (hv i)).mp (hcoeff i)).2⟩, hA⟩
  · rintro ⟨A, hA⟩
    let Ad := (⟨A.1, A.2.1⟩ : {A : Place →₀ ℕ // degree A = m})
    obtain ⟨f, hf⟩ := (hEffective c u).mpr ⟨Ad, hA⟩
    have hLocal' := hLocal c f Ad (by rw [hf]; exact hA)
    refine ⟨⟨f.1, f.2, fun i => (hLocal' i).trans ?_⟩, hf⟩
    exact (truncatedValuation_eq_iff (hv i)).mpr ⟨A.2.2.1 i, A.2.2.2 i⟩

/-- The total truncated vanishing cannot exceed the degree of the
associated effective divisor. -/
theorem jetDegreeBound_of_effectiveDivisor {K F Place : Type*}
    [AddGroup K] [DecidableEq K] [Zero F] {n m : ℕ}
    (place : Fin n ↪ Place) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i a, degree (Finsupp.single (place i) a) = a)
    (ev : F → Fin n → K × K)
    (hEffective : ∀ f, f ≠ 0 → ∃ A : Place →₀ ℕ, degree A = m ∧
      ∀ i, prefixLengthTwo (ev f i) 0 = min 2 (A (place i))) :
    ∀ f, f ≠ 0 → (∑ i, prefixLengthTwo (ev f i) 0) ≤ m := by
  intro f hf
  obtain ⟨A, hA, hLocal⟩ := hEffective f hf
  have hval (i : Fin n) : prefixLengthTwo (ev f i) 0 ≤ A (place i) :=
    (hLocal i).trans_le (min_le_right _ _)
  exact (prescribedProfile_degree_le place _ degree hplace A hval).trans_eq hA

/-- The exact averaged difference count follows from the association of each
nonzero Riemann–Roch function with its effective divisor. The inputs
`hClass`, `hEffective`, and `hLocal` describe the divisor class,
Riemann–Roch membership, and individual jet valuations. -/
theorem exactDifferenceCount_of_principalData {K G D Class Place : Type*}
    [Field K] [Fintype K] [DecidableEq K] [Group G] [CommGroup D] [Fintype Class]
    {n m : ℕ} (place : Fin n ↪ Place) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i a, degree (Finsupp.single (place i) a) = a)
    [Finite {A : Place →₀ ℕ // degree A = m}]
    (F : Class → Type*) [∀ c, Fintype (F c)] [∀ c, Zero (F c)]
    (ev : ∀ c, F c → Fin n → K × K)
    (embed : ∀ c, {f : F c // f ≠ 0} ↪ G)
    (principal : G →* D) (constants : principal.ker ≃ Kˣ)
    (representative : Class → D)
    (classOf : {A : Place →₀ ℕ // degree A = m} → Class)
    (signed : (Place →₀ ℕ) ↪ D)
    (classEmbedding : Class ↪ D ⧸ principal.range)
    (hClass : ∀ A, classEmbedding (classOf A) = (signed A.1 : D ⧸ principal.range))
    (hRepresentative : ∀ c,
      classEmbedding c = (representative c : D ⧸ principal.range))
    (hEffective : ∀ c u, (∃ f : {f : F c // f ≠ 0}, embed c f = u) ↔
      ∃ A : {A : Place →₀ ℕ // degree A = m},
        principal u * representative c = signed A.1)
    (hLocal : ∀ c (f : {f : F c // f ≠ 0}) (A : {A : Place →₀ ℕ // degree A = m}),
      principal (embed c f) * representative c = signed A.1 →
      ∀ i, prefixLengthTwo (ev c f.1 i) 0 = min 2 (A.1 (place i)))
    (v : Fin n → ℕ) (hv : ∀ i, v i ≤ 2) :
    (∑ c, (Fintype.card {f : F c // f ≠ 0 ∧ ∀ i, prefixLengthTwo (ev c f i) 0 = v i} : ℝ)) /
      Fintype.card Class =
      ((Fintype.card K - 1 : ℕ) : ℝ) / Fintype.card Class *
        (if (∑ i, v i) ≤ m then (residualDivisorCount place degree v (m - ∑ i, v i) : ℝ) else 0) := by
  let Eligible (c : Class) := {f : F c // f ≠ 0 ∧ ∀ i, prefixLengthTwo (ev c f i) 0 = v i}
  let Profile := {A : Place →₀ ℕ // degree A = m ∧
    (∀ i, v i ≤ A (place i)) ∧ (∀ i, v i < 2 → A (place i) = v i)}
  let compatible (c : Class) (u : G) :=
    ∃ f : Eligible c, embed c ⟨f.1, f.2.1⟩ = u
  have eqv (c : Class) : Eligible c ≃ {u : G // compatible c u} := by
    apply Equiv.ofBijective (fun f => ⟨embed c ⟨f.1, f.2.1⟩, ⟨f, rfl⟩⟩)
    constructor
    · intro f g h
      apply Subtype.ext
      have hh := congrArg (fun u : {u : G // compatible c u} => u.1) h
      exact congrArg (fun w : {a : F c // a ≠ 0} => w.1) ((embed c).injective hh)
    · intro u
      obtain ⟨f, hf⟩ := u.2
      exact ⟨f, Subtype.ext hf⟩
  let asDegree : Profile ↪ {A : Place →₀ ℕ // degree A = m} :=
    ⟨fun A => ⟨A.1, A.2.1⟩, fun _ _ h => Subtype.ext
      (congrArg (fun A : {A : Place →₀ ℕ // degree A = m} => A.1) h)⟩
  letI : Finite Profile := Finite.of_injective asDegree asDegree.injective
  letI : Fintype Profile := Fintype.ofFinite _
  letI (c : Class) : Fintype {u : G // compatible c u} := Fintype.ofEquiv (Eligible c) (eqv c)
  let includeDivisor : Profile ↪ D := (Function.Embedding.subtype _).trans signed
  have hVanishing :=
    jetProfile_iff_effectiveDivisor place degree F ev embed principal representative signed
      hEffective hLocal v hv
  have hAverage := divisorClassAverage_of_principalDivisor principal constants representative
    (fun A : Profile => classOf (asDegree A)) includeDivisor compatible
    (fun A c => degreeClass_eq_iff_principal principal classOf representative
      (fun A => signed A.1) classEmbedding hClass hRepresentative (asDegree A) c) hVanishing
  have hcard (c : Class) := (Fintype.card_congr (eqv c)).symm
  simp only [hcard] at hAverage
  change (∑ c, (Fintype.card (Eligible c) : ℝ)) / Fintype.card Class = _
  rw [hAverage]
  by_cases h : (∑ i, v i) ≤ m
  · rw [if_pos h]
    have he := Nat.card_congr (residualDivisorEquiv place v degree hplace m h)
    rw [Nat.card_eq_fintype_card] at he
    rw [residualDivisorCount, he]
  · rw [if_neg h]
    have hEmpty : IsEmpty Profile := ⟨fun A =>
      h ((prescribedProfile_degree_le place v degree hplace A.1 A.2.2.1).trans_eq A.2.1)⟩
    rw [Fintype.card_eq_zero_iff.mpr hEmpty, Nat.cast_zero]

open Lean in
run_cmd do
  for result in #[``effectiveDivisorZeta_one_le, ``hasSum_residualDivisorCount, ``jetProfile_iff_effectiveDivisor, ``jetDegreeBound_of_effectiveDivisor, ``exactDifferenceCount_of_principalData] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
