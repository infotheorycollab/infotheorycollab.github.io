import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ClassificationTheorems
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.EllipticSumsetBounds
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeClassification
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.NearCosetWindow
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.NextStratumDichotomy
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SharpnessConstruction
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SharpnessDescent
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.Waterhouse
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.WeierstrassDegree4Eval
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.WeierstrassDegree4Rank

/-!
# Paper-facing statements

One declaration per numbered result of the manuscript, in the form in which the result is
stated there. The Hasse interval is used in its exact form
`q + 1 - ⌊2√q⌋ ≤ |G| ≤ q + 1 + ⌊2√q⌋`, with `⌊2√q⌋ = Nat.sqrt (4 * q)`. Notation: `q = |F|`, `R_d` is `rationalNormalCone d` parametrized by `rncPoint`,
an arc is `IsArc`, `Σ_j(A)` is `restrictedSumset A j`, `G[2]` is `twoTorsion G`, and
`M(q) = waterhouseHalfMaxOrder q p m`.

The named external hypotheses `(HR3)`, `(HR-Odd)` and `(Fan)` are the `Prop`s of
`ExternalHypotheses`; the published inputs of Waterhouse (1969, Thm. 4.1) and Kaas–Buhrman
(1980) are the `Prop`s `CitedWaterhouseEvenTraces` and `CitedKaasBuhrmanBinomialMedian`.
-/

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

universe u

/-! ### Auxiliary facts -/

/-- A subset of an arc is an arc. -/
theorem IsArc.mono {F : Type*} [Field F] {r : ℕ} {S S' : Finset (Fin r → F)}
    (h : IsArc F S) (hS : S' ⊆ S) : IsArc F S' :=
  fun U hU hc => h U (hU.trans hS) hc

/-- A set lying in a coset of an index-two subgroup has at most half the group's elements,
and the group has even order. -/
theorem card_le_half_of_coset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {j : ℕ} {t : G} (h : IsIndexTwoCosetAvoiding A j t) :
    Even (Fintype.card G) ∧ 2 * A.card ≤ Fintype.card G := by
  classical
  obtain ⟨H, a, hidx, hA, -⟩ := h
  have hmul := H.index_mul_card
  rw [hidx, Nat.card_eq_fintype_card (α := G)] at hmul
  have hinj : Function.Injective (fun x : A => (⟨x.1 - a, hA x.1 x.2⟩ : H)) := by
    intro x y hxy
    have hval : x.1 - a = y.1 - a := congrArg Subtype.val hxy
    exact Subtype.ext (by have := congrArg (· + a) hval; simpa using this)
  have hle : Fintype.card A ≤ Fintype.card H := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card (α := H)] at hle
  exact ⟨⟨Nat.card H, by omega⟩, by omega⟩

/-! ### Section III -/

/-- **Lemma 1 (Secant-Avoidance Projection).** -/
theorem lemma1 {F : Type*} [Field F] [DecidableEq F] {d : ℕ} (hd : 3 ≤ d)
    (T : Finset (Option F)) (Q : Fin (d + 1) → F)
    (hT : d - 1 ≤ T.card) (hQ : Q ∉ rationalNormalCone d)
    (harc : IsArc F (T.image (rncPoint F (d + 1)) ∪ {Q})) :
    ∃ (S : Finset (Option F)) (Q' : Fin 4 → F),
      S ⊆ T ∧ S.card = d - 3 ∧ (T \ S).card = T.card - (d - 3) ∧
      Q' ∉ rationalNormalCone 3 ∧
      IsArc F ((T \ S).image (rncPoint F 4) ∪ {Q'}) :=
  secant_avoidance_projection hd T Q hT hQ harc

/-- **Theorem 1 (`R_{r-1}` extension bound under (HR3), with sharpness at `r = 4`).**
Here `r = d + 1`. -/
theorem theorem1 (hHR3 : HypothesisHR3.{u}) {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F) :
    (∀ {d : ℕ}, 3 ≤ d → ∀ (T : Finset (Option F)) (Q : Fin (d + 1) → F),
      Q ∉ rationalNormalCone d → IsArc F (T.image (rncPoint F (d + 1)) ∪ {Q}) →
      T.card ≤ (Fintype.card F + 1) / 2 + (d - 3)) ∧
    (∃ (T : Finset (Option F)) (Q : Fin 4 → F),
      T.card = (Fintype.card F + 1) / 2 ∧ Q ∉ rationalNormalCone 3 ∧
      IsArc F (T.image (rncPoint F 4) ∪ {Q})) := by
  refine ⟨fun hd T Q hQ harc => fan_free_rnc_extension_bound hodd hq hHR3 hd T Q hQ harc, ?_⟩
  obtain ⟨_, _, _, _, hSarc, ⟨T, Q₁, Q₂, hS, hT, hQ1, -, -⟩, -⟩ :=
    uniform_sharpness_all_k (d := 3) le_rfl hodd (by omega)
  refine ⟨T, Q₁, hT, hQ1, hSarc.mono ?_⟩
  rw [hS]
  intro x hx
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  tauto

/-- **Theorem 2(a) (maximum even elliptic order `2M(q)`),** given Waterhouse's Theorem 4.1. -/
theorem theorem2a {F : Type*} [Field F] [Fintype F] {p m : ℕ} [CharP F p]
    (hp : p.Prime) (hpodd : Odd p) (hq : Fintype.card F = p ^ m)
    (hWaterhouse : CitedWaterhouseEvenTraces F p m) :
    IsGreatest {N : ℕ | Even N ∧ ∃ W : WeierstrassCurve F,
      W.IsElliptic ∧ N = Nat.card W.toAffine.Point}
      (2 * waterhouseHalfMaxOrder (Fintype.card F) p m) :=
  maximum_even_elliptic_order F hp hpodd hq hWaterhouse

/-- **Theorem 2(b), group-theoretic part:** an elliptic curve of order `2M(q)` with an index-two
subgroup `H` of order `M(q)` and a point outside `H` that is not a sum of distinct points of `H`. -/
theorem theorem2b {F : Type*} [Field F] [Fintype F] {p m : ℕ} [CharP F p] [DecidableEq F]
    (hp : p.Prime) (hpodd : Odd p) (hq : Fintype.card F = p ^ m)
    (hWaterhouse : CitedWaterhouseEvenTraces F p m) :
    ∃ (W : WeierstrassCurve F) (hW : W.IsElliptic),
      letI : W.IsElliptic := hW
      ∃ (H : AddSubgroup W.toAffine.Point) (x : W.toAffine.Point),
        Nat.card H = waterhouseHalfMaxOrder (Fintype.card F) p m ∧ H.index = 2 ∧ x ∉ H ∧
        ∀ S : Finset W.toAffine.Point, (∀ y ∈ S, y ∈ H) → (∑ y ∈ S, y) ≠ x :=
  exists_maximum_elliptic_order_indexTwo F hp hpodd hq hWaterhouse

section Coupling

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Lemma 2 (Exact-Size Monotone Coupling), `p = m/(a+1)`,** given Kaas–Buhrman (1980). -/
theorem lemma2_ratio (cited : CitedKaasBuhrmanBinomialMedian)
    (A : Finset G) {m L : ℕ} (hm : 0 < m) (hmn : m ≤ A.card) (p : unitInterval)
    (hp : (p : ℝ) = m / (A.card + 1 : ℝ))
    (hT : ∀ t : G, ∃ T : Fin L → Finset G,
      (∀ l, T l ⊆ A ∧ (T l).card = 3 ∧ ∑ x ∈ T l, x = t) ∧
      Pairwise fun j l => Disjoint (T j) (T l))
    (hbound : 2 * (Fintype.card G : ℝ) * (1 - (p : ℝ) ^ 3) ^ L < 1) :
    ∃ R : Finset G, R ⊆ A ∧ R.card = m ∧ restrictedTripleSums R = Set.univ :=
  exists_exactSize_triple_cover_ratio cited A hm hmn p hp hT hbound

/-- **Lemma 2 (Exact-Size Monotone Coupling), `p = 1/2`, `m = ⌊a/2⌋`.** -/
theorem lemma2_half (A : Finset G) {m L : ℕ} (hm : m = A.card / 2) (p : unitInterval)
    (hp : (p : ℝ) = 1 / 2)
    (hT : ∀ t : G, ∃ T : Fin L → Finset G,
      (∀ l, T l ⊆ A ∧ (T l).card = 3 ∧ ∑ x ∈ T l, x = t) ∧
      Pairwise fun j l => Disjoint (T j) (T l))
    (hbound : 2 * (Fintype.card G : ℝ) * (1 - (p : ℝ) ^ 3) ^ L < 1) :
    ∃ R : Finset G, R ⊆ A ∧ R.card = m ∧ restrictedTripleSums R = Set.univ :=
  exists_exactSize_triple_cover_half A hm p hp hT hbound

end Coupling

/-! ### Section IV -/

section ClassicalIncidence
open Classical

/-- **Lemma 3 (quadrics through a `PG(3, q)` arc).** For an arc `S ⊂ F^4`:
`dim I_2(S) + h(S) = 10`; every plane meets `S` in at most 3 points, every line in at most 2,
and a plane together with a line in at most 5. -/
theorem lemma3 {F : Type*} [Field F] [DecidableEq F] {S : Finset (Fin 4 → F)}
    (harc : IsArc F S) :
    Module.finrank F (quadraticEvaluation (fun x : S => x.1)).range +
        Module.finrank F (quadraticEvaluation (fun x : S => x.1)).ker = 10 ∧
      (∀ w : Fin 4 → F, w ≠ 0 → (S.filter (fun v => ∑ j : Fin 4, w j * v j = 0)).card ≤ 3) ∧
      (∀ L : Submodule F (Fin 4 → F), Module.finrank F L = 2 →
        (S.filter (fun v => v ∈ L)).card ≤ 2) ∧
      (∀ w : Fin 4 → F, w ≠ 0 → ∀ L : Submodule F (Fin 4 → F), Module.finrank F L = 2 →
        (S.filter (fun v : Fin 4 → F => (∑ j : Fin 4, w j * v j = 0) ∨ v ∈ L)).card ≤ 5) := by
  refine ⟨?_, fun w hw => plane_card_le_three_of_arc harc w hw,
    fun L hL => line_card_le_two_of_arc harc L hL,
    fun w hw L hL => plane_union_line_card_le_five harc w hw L hL⟩
  rw [quadraticEvaluation_rank_nullity]
  decide

end ClassicalIncidence

/-- **Lemma 4 (arc lifting through a projection from a point).** -/
theorem lemma4 {F : Type*} [Field F] [DecidableEq F] {k : ℕ} (hk : 2 ≤ k)
    (π : (Fin (k + 1) → F) →ₗ[F] (Fin k → F))
    (Q : Fin (k + 1) → F) (hQ : Q ∉ rationalNormalCone k)
    (hker : ∀ v, π v = 0 ↔ ∃ c : F, v = c • Q)
    (S : Finset (Fin k → F)) (hS_arc : IsArc F S)
    (S_tilde : Finset (Option F))
    (hproj_mem : ∀ x ∈ S_tilde, π (rncPoint F (k + 1) x) ∈ S)
    (hproj_inj : Set.InjOn (fun x => π (rncPoint F (k + 1) x)) (S_tilde : Set (Option F))) :
    IsArc F (S_tilde.image (rncPoint F (k + 1)) ∪ {Q}) :=
  singular_lift_arc_property hk π Q hQ hker S hS_arc S_tilde hproj_mem hproj_inj

section Groups

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Theorem 3 (index-two coset criterion at `k = 4`) under (HR3).** -/
theorem theorem3 (hHR3 : HypothesisHR3.{u}) {q : ℕ} (hodd : Odd q) (hq : 205 ≤ q)
    (h2tor : Nat.card (twoTorsion G) ≤ 4)
    (hHasseHi : Fintype.card G ≤ q + 1 + Nat.sqrt (4 * q))
    {M : ℕ} (hMeven : Even (Fintype.card G) → Fintype.card G ≤ 2 * M)
    (A : Finset G) (hA : (q + 7) / 2 ≤ A.card) (t : G) :
    (t ∉ restrictedSumset A 4 ↔ IsIndexTwoCosetAvoiding A 4 t) ∧
      (t ∉ restrictedSumset A 4 → A.card ≤ M) := by
  have hiff := k4_elliptic_coset_necessity hHR3 hodd hq h2tor hHasseHi A hA t
  refine ⟨hiff, fun ht => ?_⟩
  obtain ⟨heven, hle⟩ := card_le_half_of_coset (hiff.mp ht)
  have := hMeven heven
  omega

/-- **Proposition 1 (elliptic-type sumset bound `|A| ≤ M(q)`) under (HR3).** -/
theorem proposition1 (hHR3 : HypothesisHR3.{u}) {q p m k : ℕ} (hodd : Odd q) (hq : 289 ≤ q)
    (h2tor : Nat.card (twoTorsion G) ≤ 4)
    (hHasseLo : q + 1 - Nat.sqrt (4 * q) ≤ Fintype.card G)
    (hHasseHi : Fintype.card G ≤ q + 1 + Nat.sqrt (4 * q))
    (hMeven : Even (Fintype.card G) → Fintype.card G ≤ 2 * waterhouseHalfMaxOrder q p m)
    (hk3 : 3 ≤ k) (hkhi : k ≤ (q + 1 - Nat.sqrt (4 * q)) / 10)
    (A : Finset G) (t : G) (havoid : t ∉ restrictedSumset A k) :
    A.card ≤ waterhouseHalfMaxOrder q p m :=
  small_field_elliptic_maximum hHR3 hq h2tor hHasseLo hHasseHi hMeven
    (two_mul_waterhouseHalfMaxOrder_ge p m hodd) hk3 hkhi A t havoid

end Groups

/-- **Theorem 4(a) (length `q + 1`) under (HR3).** The code dimension is `d = e + 1 ≥ 4`.
(i) `R_{d-1}` branch, (ii) lifted `R_d` branch, (iii) elliptic-type branch. -/
theorem theorem4a (hHR3 : HypothesisHR3.{u}) {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 337 ≤ Fintype.card F)
    {e : ℕ} (he : 3 ≤ e) (hd_le : 2 * (e + 1) + 3 ≤ Fintype.card F + 1) :
    (∀ (T : Finset (Option F)) (Q : Fin (e + 1) → F),
      Fintype.card F - 1 ≤ T.card → Q ∉ rationalNormalCone e →
      ¬ IsArc F (T.image (rncPoint F (e + 1)) ∪ {Q})) ∧
    (∀ (T : Finset (Option F)) (Q : Fin (e + 2) → F),
      Fintype.card F ≤ T.card → Q ∉ rationalNormalCone (e + 1) →
      ¬ IsArc F (T.image (rncPoint F (e + 2)) ∪ {Q})) ∧
    (∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Nat.card (twoTorsion G) ≤ 4 →
      Fintype.card G ≤ Fintype.card F + 1 + Nat.sqrt (4 * Fintype.card F) →
      ∀ A : Finset G, A.card = Fintype.card F + 1 → restrictedSumset A (e + 1) = Set.univ) := by
  obtain ⟨h1, h2⟩ := fan_free_length_q_add_one_rnc_obstruction hodd (by omega) hHR3 he hd_le
  refine ⟨h1, h2, fun G _ _ _ h2tor hHi A hA => ?_⟩
  exact fan_free_length_q_add_one_elliptic_obstruction hHR3 hodd hq h2tor hHi (by omega)
    (by omega) A hA

/-- **Theorem 4(b) (length above `M(q)` for `4 ≤ k ≤ ⌊√q⌋`) under (HR3).** The code dimension
is `k = e + 1`. -/
theorem theorem4b (hHR3 : HypothesisHR3.{u}) {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 289 ≤ Fintype.card F) (p m : ℕ)
    {e n : ℕ} (he : 3 ≤ e) (hk_sqrt : e + 1 ≤ Nat.sqrt (Fintype.card F))
    (hn : waterhouseHalfMaxOrder (Fintype.card F) p m + 1 ≤ n) :
    (∀ (T : Finset (Option F)) (Q : Fin (e + 1) → F),
      n - 2 ≤ T.card → Q ∉ rationalNormalCone e →
      ¬ IsArc F (T.image (rncPoint F (e + 1)) ∪ {Q})) ∧
    (∀ (T : Finset (Option F)) (Q : Fin (e + 2) → F),
      n - 1 ≤ T.card → Q ∉ rationalNormalCone (e + 1) →
      ¬ IsArc F (T.image (rncPoint F (e + 2)) ∪ {Q})) ∧
    (∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Nat.card (twoTorsion G) ≤ 4 →
      Fintype.card F + 1 - Nat.sqrt (4 * Fintype.card F) ≤ Fintype.card G →
      Fintype.card G ≤ Fintype.card F + 1 + Nat.sqrt (4 * Fintype.card F) →
      (Even (Fintype.card G) →
        Fintype.card G ≤ 2 * waterhouseHalfMaxOrder (Fintype.card F) p m) →
      ∀ A : Finset G, n ≤ A.card → restrictedSumset A (e + 1) = Set.univ) := by
  have hMlo := two_mul_waterhouseHalfMaxOrder_ge (q := Fintype.card F) p m hodd
  obtain ⟨h1, h2⟩ := fan_free_sqrt_regime_rnc_obstruction hodd hq hHR3 he hk_sqrt hMlo hn
  refine ⟨h1, h2, fun G _ _ _ h2tor hLo hHi hMeven A hA => ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro t
  by_contra ht
  have hk := (threshold_289_ineqs hq hLo).2
  have := proposition1 hHR3 hodd hq h2tor hLo hHi hMeven (k := e + 1) (by omega) (by omega)
    A t ht
  omega

/-! ### Section V -/

section GeneralK

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Proposition 2 (smooth elliptic inverse-sum criterion, `q ≥ 3415`)** under (HR3) and
(HR-Odd), given Kaas–Buhrman (1980). The finite window `N < 4200` is `nearCoset_window`. -/
theorem proposition2 (hHR3 : HypothesisHR3.{u}) (hHROdd : HypothesisHROdd.{u})
    (hKB : CitedKaasBuhrmanBinomialMedian)
    {q j : ℕ} (hodd : Odd q) (hq : 3415 ≤ q)
    (h2tor : Nat.card (twoTorsion G) ≤ 4)
    (hHasseLo : q + 1 - Nat.sqrt (4 * q) ≤ Fintype.card G)
    (hHasseHi : Fintype.card G ≤ q + 1 + Nat.sqrt (4 * q))
    (A : Finset G) (hA : (q + 7) / 2 ≤ A.card)
    (hj3 : 3 ≤ j) (hjhalf : j ≤ A.card / 2) (t : G) :
    t ∉ restrictedSumset A j ↔ IsIndexTwoCosetAvoiding A j t :=
  smooth_elliptic_inverse_sum hHR3 hHROdd hKB hodd hq h2tor hHasseLo hHasseHi
    (fun hN => nearCoset_window hq hHasseLo hHasseHi hN) A hA hj3 hjhalf t

end GeneralK

/-- **Theorem 5 (general `k`, `q ≥ 24583`)** under (Fan), (HR3), (HR-Odd), given Kaas–Buhrman.
(i) Both rational-normal-curve branches are excluded; (ii) in the elliptic-type branch the
evaluation set lies in an index-two coset avoiding the target, hence has at most `M` points. -/
theorem theorem5 (hFan : HypothesisFan.{u}) (hHR3 : HypothesisHR3.{u})
    (hHROdd : HypothesisHROdd.{u}) (hKB : CitedKaasBuhrmanBinomialMedian)
    {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 24583 ≤ Fintype.card F) {k n : ℕ} (hk4 : 4 ≤ k)
    (hn_k : 2 * k + 3 ≤ n) (hn_q : (Fintype.card F + 7) / 2 ≤ n) :
    (∀ {d : ℕ} (T : Finset (Option F)) (Q : Fin (d + 1) → F),
      ((d + 1 = k ∧ n - 2 ≤ T.card ∧ n ≤ T.card + 2) ∨
        (d + 1 = k + 1 ∧ n - 1 ≤ T.card ∧ n ≤ T.card + 1)) →
      Q ∉ rationalNormalCone d → ¬ IsArc F (T.image (rncPoint F (d + 1)) ∪ {Q})) ∧
    (∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Nat.card (twoTorsion G) ≤ 4 →
      Fintype.card F + 1 - Nat.sqrt (4 * Fintype.card F) ≤ Fintype.card G →
      Fintype.card G ≤ Fintype.card F + 1 + Nat.sqrt (4 * Fintype.card F) →
      ∀ {M : ℕ}, (Even (Fintype.card G) → Fintype.card G ≤ 2 * M) →
      ∀ (A : Finset G), A.card = n → ∀ t : G, t ∉ restrictedSumset A k →
        IsIndexTwoCosetAvoiding A k t ∧ A.card ≤ M) := by
  refine ⟨fun T Q hr hQ => general_k_fan_rnc_exclusion hFan hodd hq hk4 hn_k hn_q T Q hr hQ,
    fun G _ _ _ h2tor hLo hHi M hMeven A hA t ht => ?_⟩
  have hcos := (proposition2 hHR3 hHROdd hKB hodd (by omega) h2tor hLo hHi A (by omega)
    (by omega) (by omega) t).mp ht
  obtain ⟨heven, hle⟩ := card_le_half_of_coset hcos
  have := hMeven heven
  exact ⟨hcos, by omega⟩

/-- **Theorem 6 (uniform sharpness of `n ≥ (q + 7)/2` at every `k = d + 1 ≥ 4`).** -/
theorem theorem6 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 3 ≤ d) (hodd : Odd (Fintype.card F))
    (hq : 4 * (d + 1) + 1 ≤ Fintype.card F) :
    ∃ (δ : F) (hns : ¬ IsSquare δ) (S : Finset (Fin (d + 1) → F)),
      S.card = (Fintype.card F + 5) / 2 ∧
      IsArc F S ∧
      (∃ (T : Finset (Option F)) (Q₁ Q₂ : Fin (d + 1) → F),
        S = T.image (rncPoint F (d + 1)) ∪ {Q₁, Q₂} ∧ T.card = (Fintype.card F + 1) / 2 ∧
        Q₁ ∉ rationalNormalCone d ∧ Q₂ ∉ rationalNormalCone d ∧ Q₁ ≠ Q₂) ∧
      letI : Field (QuadExt F δ) := QuadExt.fieldInst hns
      ∃ (Φ : (Fin (d + 1) → QuadExt F δ) ≃ₗ[QuadExt F δ] (Fin (d + 1) → QuadExt F δ)),
        Module.finrank (QuadExt F δ)
          (quadraticEvaluation (fun x : S => fun i => QuadExt.ofF (δ := δ) (x.1 i))).range =
            2 * d + 2 ∧
        quadraticHull (Set.range (fun x : S => Φ (fun i => QuadExt.ofF (δ := δ) (x.1 i)))) =
          rationalNormalCone d ∪ endpointChordCone d :=
  uniform_sharpness_all_k hd hodd hq

/-! ### Section VI -/

/-- **Theorem 7 (`k = 4`, `h(C) = 9`): a unique quadric.** The space of quadrics through the
columns is one-dimensional and the quadratic hull is the zero set of its generator. -/
theorem theorem7 {F : Type*} [Field F] {ι : Type*} (v : ι → Fin 4 → F)
    (h : Module.finrank F (quadraticEvaluation v).range = 9) :
    Module.finrank F (quadraticEvaluation v).ker = 1 ∧
      ∃ Q : Quadric F 4, Q ≠ 0 ∧ (quadraticEvaluation v).ker = F ∙ Q ∧
        quadraticHull (Set.range v) = { x | evalQuadric Q x = 0 } :=
  ⟨quadric_dimension_one v h, quadraticHull_single_quadric v h⟩

/-- `M(9) = 8 < 9`, used in the discussion of the shortened Glynn code. -/
theorem M9_lt_nine : waterhouseHalfMaxOrder 9 3 2 < 9 := glynn_shortened_length_gt_M9

/-! ### Added paper-facing statements (Corollary 1, Lemma 3, Strengthened Theorem 4) -/

/-- **Corollary 1 (`cor:sharpness-descent`):** Over `F_q` (odd `q ≥ 4k + 1`, `k = d + 1 ≥ 4`), the
sharpness arc `S` of Theorem 5 generates an `[(q + 5)/2, k]_q` non-GRS MDS code `C` with
`h(C) = 2k` and `F_q`-quadratic hull `R_{k-1}(F_q) ∪ span_{F_q}{Q₁, Q₂}`. -/
theorem corollary1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 3 ≤ d) (hodd : Odd (Fintype.card F))
    (hq : 4 * (d + 1) + 1 ≤ Fintype.card F) :
    ∃ (S : Finset (Fin (d + 1) → F)) (T : Finset (Option F)) (Q₁ Q₂ : Fin (d + 1) → F)
      (e : Fin ((Fintype.card F + 5) / 2) ≃ S),
      S = T.image (rncPoint F (d + 1)) ∪ {Q₁, Q₂} ∧
      T.card = (Fintype.card F + 1) / 2 ∧
      Q₁ ∉ rationalNormalCone d ∧ Q₂ ∉ rationalNormalCone d ∧ Q₁ ≠ Q₂ ∧
      IsArc F S ∧
      let C := generatedCode (fun i => (e i).1)
      IsMDSCode C (d + 1) ∧
      Module.finrank F (C * C) = 2 * (d + 1) ∧
      ¬ IsProjectiveGRSCode C (d + 1) ∧
      quadraticHull (S : Set (Fin (d + 1) → F)) =
        rationalNormalCone d ∪ (Submodule.span F ({Q₁, Q₂} : Set (Fin (d + 1) → F)) : Set _) :=
  sharpness_descent hd hodd hq

/-- **Lemma 3 (`lem:weierstrass-eval`):** Explicit degree-4 Weierstrass evaluation maps `ψ₀` and
`ψ_{P_*}` on an elliptic curve `W/F`:
(a) `ψ₀`: four distinct points summing to `0` have linearly dependent images;
(b)(i) `ψ_{P_*}`: injectivity up to scaling and exact common zero locus of `Q₁*, Q₂*`;
(b)(ii) `ψ_{P_*}`: four distinct points summing to `t = -P_*` have linearly dependent images;
(b)(iii) `ψ_{P_*}`: any nonzero hyperplane meets at most `4` points, and any `3` distinct points
have linearly independent images;
(b)(iv) `ψ_{P_*}`: on any subset `A ⊆ H` of a subgroup `H` with `t ∉ H`, `ψ_{P_*}(A)` is an arc
of size `|A|`, and if `|A| ≥ 23` then its Schur-square dimension is `8`. -/
theorem lemma3_weierstrass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (x₀ : F) (hPstar : W.toAffine.Nonsingular x₀ 0) :
    (∀ P₁ P₂ P₃ P₄ : W.toAffine.Point,
      P₁ ≠ P₂ → P₁ ≠ P₃ → P₁ ≠ P₄ → P₂ ≠ P₃ → P₂ ≠ P₄ → P₃ ≠ P₄ →
      P₁ + P₂ + P₃ + P₄ = 0 →
      ¬ LinearIndependent F ![psiZero W P₁, psiZero W P₂, psiZero W P₃, psiZero W P₄]) ∧
    (∀ (P Q : W.toAffine.Point) (c : F), c ≠ 0 →
      psiPstar W x₀ hPstar P = c • psiPstar W x₀ hPstar Q → P = Q) ∧
    (∀ v : Fin 4 → F, v ≠ 0 →
      ((evalQuadric (Q1Star W x₀) v = 0 ∧ evalQuadric (Q2Star W x₀) v = 0) ↔
        ∃ (P : W.toAffine.Point) (c : F), c ≠ 0 ∧ v = c • psiPstar W x₀ hPstar P)) ∧
    (∀ P₁ P₂ P₃ P₄ : W.toAffine.Point,
      P₁ ≠ P₂ → P₁ ≠ P₃ → P₁ ≠ P₄ → P₂ ≠ P₃ → P₂ ≠ P₄ → P₃ ≠ P₄ →
      P₁ + P₂ + P₃ + P₄ = targetPoint W x₀ hPstar →
      ¬ LinearIndependent F ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
        psiPstar W x₀ hPstar P₃, psiPstar W x₀ hPstar P₄]) ∧
    (∀ (c : Fin 4 → F), c ≠ 0 → ∀ S : Finset W.toAffine.Point,
      (∀ P ∈ S, ∑ j : Fin 4, c j * psiPstar W x₀ hPstar P j = 0) → S.card ≤ 4) ∧
    (∀ P₁ P₂ P₃ : W.toAffine.Point, P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
      LinearIndependent F ![psiPstar W x₀ hPstar P₁, psiPstar W x₀ hPstar P₂,
        psiPstar W x₀ hPstar P₃]) ∧
    (∀ (H : AddSubgroup W.toAffine.Point), targetPoint W x₀ hPstar ∉ H →
      ∀ (A : Finset W.toAffine.Point), (∀ P ∈ A, P ∈ H) →
        (A.image (psiPstar W x₀ hPstar)).card = A.card ∧
        IsArc F (A.image (psiPstar W x₀ hPstar)) ∧
        (23 ≤ A.card →
          Module.finrank F (quadraticEvaluation (fun P : A => psiPstar W x₀ hPstar P.1)).range = 8)) :=
  ⟨fun P₁ P₂ P₃ P₄ h12 h13 h14 h23 h24 h34 hsum =>
      psiZero_dep_of_sum_eq_zero W P₁ P₂ P₃ P₄ h12 h13 h14 h23 h24 h34 hsum,
   fun _ _ _ hc h => psiPstar_not_proportional W x₀ hPstar hc h,
   fun v hv => psiPstar_quadrics_iff W x₀ hPstar v hv,
   fun P₁ P₂ P₃ P₄ h12 h13 h14 h23 h24 h34 hsum =>
      psiPstar_dep_of_sum_eq_target W x₀ hPstar P₁ P₂ P₃ P₄ h12 h13 h14 h23 h24 h34 hsum,
   fun c hc S hS => psiPstar_hyperplane_card_le_four W x₀ hPstar c hc S hS,
   fun P₁ P₂ P₃ h12 h13 h23 => psiPstar_three_li W x₀ hPstar P₁ P₂ P₃ h12 h13 h23,
   fun H ht A hAH =>
      let ⟨hcard, harc⟩ := psiPstar_subset_isArc W x₀ hPstar H ht A hAH
      ⟨hcard, harc, fun h23 => psiPstar_subset_schurRank_eq_eight W x₀ hPstar H ht A hAH h23⟩⟩

/-- **Theorem 4 (`thm:k4-code-class`, strengthened):** For odd `q = p^m ≥ 205` and every length
`n ≥ (q + 7)/2`, assuming `(HR3)`, Hasse's bound (`CitedHasseBound`), and Waterhouse's Theorem 4.1
(`CitedWaterhouseEvenTraces`):
(a) an `[n, 4]_q` code `C` is MDS with `h(C) = 8` iff `C` is monomially equivalent to the
`psiPstar`-evaluation code of an `n`-element subset `A ⊆ H` of an index-two subgroup `H ≤ W(F_q)`
of an elliptic curve `W/F_q` with `P_* = (x₀, 0)` and `t = -P_* ∉ H`;
(b) such codes exist iff `n ≤ M(q)`. -/
theorem theorem4_classification
    (hHR3 : HypothesisHR3.{u}) {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hHasse : CitedHasseBound F)
    {p m : ℕ} [CharP F p] (hp : p.Prime) (hpodd : Odd p) (hq_pow : Fintype.card F = p ^ m)
    (hq : 205 ≤ Fintype.card F) (hWaterhouse : CitedWaterhouseEvenTraces F p m)
    {n : ℕ} (hn_lo : (Fintype.card F + 7) / 2 ≤ n) :
    (∀ C : Submodule F (Fin n → F),
      (IsMDSCode C 4 ∧ Module.finrank F (C * C) = 8) ↔
        ∃ (W : WeierstrassCurve F) (_ : W.IsElliptic) (x₀ : F)
          (hPstar : W.toAffine.Nonsingular x₀ 0)
          (H : AddSubgroup W.toAffine.Point) (A : Finset W.toAffine.Point)
          (e : Fin n ≃ A),
          H.index = 2 ∧ targetPoint W x₀ hPstar ∉ H ∧
          (∀ P ∈ A, P ∈ H) ∧
          MonomiallyEquivalent C (generatedCode (fun i => psiPstar W x₀ hPstar (e i).1))) ∧
    ((∃ C : Submodule F (Fin n → F), IsMDSCode C 4 ∧ Module.finrank F (C * C) = 8) ↔
      n ≤ waterhouseHalfMaxOrder (Fintype.card F) p m) :=
  k4_code_classification hHR3 hHasse hp hpodd hq_pow hq hWaterhouse hn_lo

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
