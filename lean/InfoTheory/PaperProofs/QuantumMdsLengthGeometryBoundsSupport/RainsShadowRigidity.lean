import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.RainsShadow
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.QuantumPrelim

/-!
# Section IV (Theorem 2): Rains Shadow Phase Transition, Closure, and Pure-Projection Rigidity

Formalizes Theorem 2 (`thm:shadow`, parts (a), (b), (c)) of
`paper/quantum-mds-length-geometry-bounds/main.tex`, plus the exact `q = 3` shadow exclusions
used by Theorem 3 (`thm:q3`):
- **Theorem 2(a) (`formal_shadow_ame_eq`, `ame_Br_bounds`, `rains_shadow_ge_six_all_qmds`,
  `rains_shadow_le_five_neg`)**:
  - Closed-form Rains shadow `2^n q^{m_C} S_j(n, m_C, q)` (Eq. (12)).
  - AME identity `2^{2r} q^r S_{2r} = 2 ((q-1)^2 / q)^r + (-1)^{r+1} B_r` (Eq. (13)) with
    `(1 - 2/q) C(2r, r) < B_r < C(2r, r)` for all `q ≥ 2, r ≥ 1`.
  - Exact `q = 5 / q = 6` phase transition: for every `q ≥ 6`, `d ≥ 2`, `n ≥ 2d - 2`,
    `S_j(n, n - d + 1, q) ≥ 0` for all `0 ≤ j ≤ n` (strictly `> 0` whenever `n ≥ 2d - 1`);
    conversely, for every `q ∈ {2, 3, 4, 5}`, `S_{2r}(2r, r, q) < 0` for all sufficiently large
    even `r` (and all even `r ≥ 2` when `q = 2`).
- **Theorem 2(b) (`formal_shadow_shortening_rec`, `haar_proj_shadow_closure`)**:
  - Purely algebraic shortening recursion
    `S_j(n - 1, m_C, q) = ((n - j)/n) S_j(n, m_C, q) + ((j + 1)/n) S_{j+1}(n, m_C, q)` (Eq. (15)).
  - Site-independent Haar-averaged pure-projection identity
    `E_v[S_j(P_v)] = (2q / (q + 1)) * ((n - j)/n) S_j(P)`.
- **Theorem 2(c) (`one_site_rigidity_enumerator`, `one_site_gram_isotropy_eval`,
  `two_site_bell_rigidity_eq`, `q3_twosite_pinch_barrier`)**:
  - Universal one-site rigidity `A_{m_C}(P_v) = (q - 1) C(n - 1, m_C)` and all-`q` `su(q)`-isotropy
    `G^{(m_C)} = q C(n - 1, m_C) I_{q^2 - 1}` (Eq. (16)).
  - Universal two-site Bell-state rigidity at `d = 4, n = Q + 2`: Eq. (17).
  - Two-site distance barrier on `((11, 3^3, 5))_3`: `A_7 = 288 - 3t`, `A_8 = 144 + 3t`,
    `A_9 = 296 - t`, `B_3 = t`, `S_9 = (t - 24) / 373248 ≥ 0`, forcing `24 ≤ t ≤ 96` (Eq. (18)),
    with exact Haar means `42` (product) and `84` (Bell).
- **Exact `q = 3` shadow exclusions (`q3_shadow_exclusions_for_thm3`)**:
  Every `(n, d)` with `q = 3`, `2d - 2 ≤ n ≤ d + 7`, and (`d ≥ 7` or (`d = 6` and `n > 10`))
  admits an explicit `j ≤ n` with `formalShadowQ n (n - d + 1) 3 j < 0`.
-/

namespace InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds

open scoped BigOperators

/-! ### Part 1: Formal Rains Shadow `S_T(n, m, q)` and `S_j(n, m, q)` (Eq. (12)) -/

/-- Subset-level formal Rains shadow `S_T(n, m, q) := 2^{-n} q^{-m} ∑_{S ⊆ [n]} (-1)^{|S ∩ T|} q^{||S| - m|}`. -/
noncomputable def formalShadowT (n m q : ℕ) (T : Finset (Fin n)) : ℝ :=
  ((2 : ℝ) ^ n * (q : ℝ) ^ m)⁻¹ *
    ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * (q : ℝ) ^ (Int.natAbs ((S.card : ℤ) - (m : ℤ)))

/-- Weight-`j` formal Rains shadow `S_j(n, m, q) := ∑_{|T| = j} S_T(n, m, q)`. -/
noncomputable def formalShadow (n m q j : ℕ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j, formalShadowT n m q T

/-- Krawtchouk coefficient `K_j(s; n) = [x^{n-j} y^j] (x + y)^{n-s} (x - y)^s`. -/
def krawtchouk (n s j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (j + 1), (-1 : ℤ) ^ t * (s.choose t : ℤ) * ((n - s).choose (j - t) : ℤ)

/-- Closed-form integer scaled shadow `2^n q^m S_j(n, m, q)` from Eq. (12). -/
def scaledShadowInt (n m q j : ℕ) : ℤ :=
  ∑ s ∈ Finset.range (n + 1),
    (n.choose s : ℤ) * (q : ℤ) ^ (Int.natAbs ((s : ℤ) - (m : ℤ))) * krawtchouk n s j

/-- Rational formal Rains shadow `S_j(n, m, q) ∈ ℚ`. -/
def formalShadowQ (n m q j : ℕ) : ℚ :=
  (scaledShadowInt n m q j : ℚ) / ((2 : ℚ) ^ n * (q : ℚ) ^ m)

/-- Key combinatorial identity: for fixed `S ⊆ Fin n` of size `s`,
`∑_{|T| = j} (-1)^{|S ∩ T|} = krawtchouk n s j`. -/
lemma sum_powersetCard_neg_one_inter (n j : ℕ) (S : Finset (Fin n)) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (-1 : ℝ) ^ (S ∩ T).card =
      (krawtchouk n S.card j : ℝ) := by
  -- Fiber T by t = (S ∩ T).card ∈ range (j + 1)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin n) => (S ∩ T).card)
    (t := Finset.range (j + 1)) (fun T hT => by
      rw [Finset.mem_powersetCard] at hT
      rw [Finset.mem_range]
      have : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
      omega)]
  simp only [krawtchouk, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  -- Every T in the fiber has (-1)^|(S ∩ T)| = (-1)^t, and fiber size = C(|S|, t) * C(n - |S|, j - t)!
  have hconst : ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun T => (S ∩ T).card = t),
      (-1 : ℝ) ^ (S ∩ T).card =
      ((((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun T => (S ∩ T).card = t)).card : ℝ) *
        (-1 : ℝ) ^ t := by
    trans ∑ _T ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun T => (S ∩ T).card = t),
        (-1 : ℝ) ^ t
    · exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
    · rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcard : (((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun T => (S ∩ T).card = t)).card =
      S.card.choose t * (n - S.card).choose (j - t) := by
    have hbij : (((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun T => (S ∩ T).card = t)).card =
        ((S.powersetCard t) ×ˢ (Sᶜ.powersetCard (j - t))).card := by
      refine Finset.card_bij (fun T _ => (S ∩ T, Sᶜ ∩ T)) ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_left, hT.2⟩, ⟨Finset.inter_subset_left, ?_⟩⟩
        have hdisj : Disjoint (S ∩ T) (Sᶜ ∩ T) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
        have hunion : (S ∩ T) ∪ (Sᶜ ∩ T) = T := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, hT.1.2, hT.2] at hsum
        show (Sᶜ ∩ T).card = j - t; omega
      · intro T₁ _ T₂ _ heq
        have h1 : S ∩ T₁ = S ∩ T₂ := congr_arg Prod.fst heq
        have h2 : Sᶜ ∩ T₁ = Sᶜ ∩ T₂ := congr_arg Prod.snd heq
        ext x; by_cases hx : x ∈ S
        · have := Finset.ext_iff.mp h1 x; simp [hx] at this; exact this
        · have := Finset.ext_iff.mp h2 x; simp [hx] at this; exact this
      · rintro ⟨A, B⟩ hAB
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro x hxA hxB
          exact (Finset.mem_compl.mp (hAB.2.1 hxB)) (hAB.1.1 hxA)
        refine ⟨A ∪ B, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hAB.1.2, hAB.2.2]; omega⟩, ?_⟩
          have hSA : S ∩ (A ∪ B) = A := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxS, hxA | hxB⟩
              · exact hxA
              · exact absurd hxS (Finset.mem_compl.mp (hAB.2.1 hxB))
            · intro hxA; exact ⟨hAB.1.1 hxA, Or.inl hxA⟩
          rw [hSA, hAB.1.2]
        · ext x
          · simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxS, hxA | hxB⟩
              · exact hxA
              · exact absurd hxS (Finset.mem_compl.mp (hAB.2.1 hxB))
            · intro hxA; exact ⟨hAB.1.1 hxA, Or.inl hxA⟩
          · simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
            constructor
            · rintro ⟨hxS, hxA | hxB⟩
              · exact absurd (hAB.1.1 hxA) hxS
              · exact hxB
            · intro hxB; exact ⟨Finset.mem_compl.mp (hAB.2.1 hxB), Or.inr hxB⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_compl, Fintype.card_fin]
  rw [hcard, Nat.cast_mul]; ring

/-- **Eq. (12) equivalence**: `formalShadow n m q j = (formalShadowQ n m q j : ℝ)`. -/
theorem formalShadow_eq_cast (n m q j : ℕ) :
    formalShadow n m q j = (formalShadowQ n m q j : ℝ) := by
  simp only [formalShadow, formalShadowT, formalShadowQ, scaledShadowInt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ S : Finset (Fin n),
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (-1 : ℝ) ^ (S ∩ T).card * (q : ℝ) ^ (Int.natAbs ((S.card : ℤ) - (m : ℤ))) =
      ∑ s ∈ Finset.range (n + 1),
        (n.choose s : ℝ) * (q : ℝ) ^ (Int.natAbs ((s : ℤ) - (m : ℤ))) * (krawtchouk n s j : ℝ) := by
    have h1 : ∀ S : Finset (Fin n),
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          (-1 : ℝ) ^ (S ∩ T).card * (q : ℝ) ^ (Int.natAbs ((S.card : ℤ) - (m : ℤ))) =
        (q : ℝ) ^ (Int.natAbs ((S.card : ℤ) - (m : ℤ))) * (krawtchouk n S.card j : ℝ) := fun S => by
      rw [← Finset.sum_mul, sum_powersetCard_neg_one_inter, mul_comm]
    simp_rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card)
      (t := Finset.range (n + 1)) (fun S _ => by
        rw [Finset.mem_range]
        have : S.card ≤ n := by simpa using Finset.card_le_univ S
        omega)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = s) =
        (Finset.univ : Finset (Fin n)).powersetCard s := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt]
    trans ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (q : ℝ) ^ (Int.natAbs ((s : ℤ) - (m : ℤ))) * (krawtchouk n s j : ℝ)
    · exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
  rw [hinner]
  push_cast
  rw [div_eq_inv_mul]

/-- Subset-level symmetry: `formalShadowT n m q T` depends only on `T.card`! -/
lemma formalShadowT_eq_of_card_eq {n m q : ℕ} {T₁ T₂ : Finset (Fin n)} (h : T₁.card = T₂.card) :
    formalShadowT n m q T₁ = formalShadowT n m q T₂ := by
  -- Transport along a permutation π : Equiv.Perm (Fin n) sending T₁ to T₂
  have hcompl : T₁ᶜ.card = T₂ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, h]
  let e1 : {x // x ∈ T₁} ≃ {x // x ∈ T₂} := Fintype.equivOfCardEq (by simp [h])
  let e2 : {x // x ∈ T₁ᶜ} ≃ {x // x ∈ T₂ᶜ} := Fintype.equivOfCardEq (by simp [Finset.card_compl, h])
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i => if hi : i ∈ T₁ then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1
      invFun := fun j => if hj : j ∈ T₂ then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ T₁
        · simp [hi, (e1 ⟨i, hi⟩).2]
        · have hni : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ T₂ :=
            Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
          simp [hi, hni]
      right_inv := fun j => by
        by_cases hj : j ∈ T₂
        · simp [hj, (e1.symm ⟨j, hj⟩).2]
        · have hnj : (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ T₁ :=
            Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          simp [hj, hnj] }
  have hπT : T₁.image π = T₂ := by
    ext j; simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; simp [π, hi, (e1 ⟨i, hi⟩).2]
    · intro hj; refine ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, ?_⟩
      simp [π, (e1.symm ⟨j, hj⟩).2]
  simp only [formalShadowT]
  congr 1
  let eS : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun S => S.image π
      invFun := fun S => S.image π.symm
      left_inv := fun S => by ext i; simp [Finset.mem_image]
      right_inv := fun S => by ext j; simp [Finset.mem_image] }
  conv_rhs => rw [← Equiv.sum_comp eS]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hScard : (eS S).card = S.card := Finset.card_image_of_injective S π.injective
  have hinter : (eS S ∩ T₂).card = (S ∩ T₁).card := by
    rw [← hπT, show eS S ∩ T₁.image π = (S ∩ T₁).image π from (Finset.image_inter S T₁ π.injective).symm]
    exact Finset.card_image_of_injective _ π.injective
  rw [hScard, hinter]

/-! ### Part 2: Theorem 2(b) — Purely Algebraic Formal Shortening Recursion (Eq. (15)) -/

/-- Subset-level shortening identity: for any `T' ⊆ Fin n`,
`S_{T'}(n, m, q) = S_{T'}(n + 1, m, q) + S_{T' ∪ {last}}(n + 1, m, q)`! -/
lemma formalShadowT_shortening (n m q : ℕ) (T' : Finset (Fin n)) :
    formalShadowT n m q T' =
      formalShadowT (n + 1) m q (T'.image Fin.castSucc) +
      formalShadowT (n + 1) m q (insert (Fin.last n) (T'.image Fin.castSucc)) := by
  simp only [formalShadowT]
  rw [← mul_add, ← Finset.sum_add_distrib]
  -- For each S ⊆ Fin (n + 1), if last ∈ S then (-1)^{|S ∩ T|} + (-1)^{|S ∩ (T ∪ {last})|} = 0,
  -- while if last ∉ S then both equal (-1)^{|S ∩ T|}, giving 2 * (-1)^{|S ∩ T|}!
  have hterm : ∀ S : Finset (Fin (n + 1)),
      (-1 : ℝ) ^ (S ∩ T'.image Fin.castSucc).card * (q : ℝ) ^ (Int.natAbs ((S.card : ℤ) - (m : ℤ))) +
      (-1 : ℝ) ^ (S ∩ insert (Fin.last n) (T'.image Fin.castSucc)).card * (q : ℝ) ^ (Int.natAbs ((S.card : ℤ) - (m : ℤ))) =
      if Fin.last n ∉ S then
        2 * ((-1 : ℝ) ^ (S ∩ T'.image Fin.castSucc).card * (q : ℝ) ^ (Int.natAbs ((S.card : ℤ) - (m : ℤ))))
      else 0 := by
    intro S
    have hnot_in : Fin.last n ∉ T'.image Fin.castSucc := by
      intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    by_cases hlast : Fin.last n ∈ S
    · rw [if_neg (not_not.mpr hlast)]
      have hins : S ∩ insert (Fin.last n) (T'.image Fin.castSucc) =
          insert (Fin.last n) (S ∩ T'.image Fin.castSucc) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxS, rfl | hxT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxS, hxT⟩
        · rintro (rfl | ⟨hxS, hxT⟩)
          · exact ⟨hlast, Or.inl rfl⟩
          · exact ⟨hxS, Or.inr hxT⟩
      have hnot2 : Fin.last n ∉ S ∩ T'.image Fin.castSucc := fun h => hnot_in (Finset.mem_inter.mp h).2
      rw [hins, Finset.card_insert_of_notMem hnot2, pow_succ]; ring
    · rw [if_pos hlast]
      have heq : S ∩ insert (Fin.last n) (T'.image Fin.castSucc) = S ∩ T'.image Fin.castSucc := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxS, rfl | hxT⟩
          · exact absurd hxS hlast
          · exact ⟨hxS, hxT⟩
        · rintro ⟨hxS, hxT⟩; exact ⟨hxS, Or.inr hxT⟩
      rw [heq]; ring
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  -- Biject {S ⊆ Fin (n+1) | last ∉ S} with Finset (Fin n) via image Fin.castSucc!
  have hbij : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => Fin.last n ∉ S),
      (-1 : ℝ) ^ (S ∩ T'.image Fin.castSucc).card * (q : ℝ) ^ (Int.natAbs ((S.card : ℤ) - (m : ℤ))) =
      ∑ S' : Finset (Fin n),
        (-1 : ℝ) ^ (S' ∩ T').card * (q : ℝ) ^ (Int.natAbs ((S'.card : ℤ) - (m : ℤ))) := by
    refine (Finset.sum_bij (fun (S' : Finset (Fin n)) _ => S'.image Fin.castSucc) ?_ ?_ ?_ ?_).symm
    · intro S' _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => ?_⟩
      rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    · intro S₁ _ S₂ _ heq
      ext i
      have h1 := Finset.ext_iff.mp heq (Fin.castSucc i)
      simp only [Finset.mem_image] at h1
      constructor
      · intro hi1; rcases h1.mp ⟨i, hi1, rfl⟩ with ⟨j, hj2, hji⟩
        exact (Fin.castSucc_injective n hji) ▸ hj2
      · intro hi2; rcases h1.mpr ⟨i, hi2, rfl⟩ with ⟨j, hj1, hji⟩
        exact (Fin.castSucc_injective n hji) ▸ hj1
    · intro S hS
      have hnot := (Finset.mem_filter.mp hS).2
      let S' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => Fin.castSucc i ∈ S)
      refine ⟨S', Finset.mem_univ _, ?_⟩
      ext x
      simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hne : x ≠ Fin.last n := fun h => hnot (h ▸ hx)
        exact ⟨x.castPred hne, by simpa using hx, Fin.castSucc_castPred x hne⟩
    · intro S' _
      have hScard : (S'.image Fin.castSucc).card = S'.card :=
        Finset.card_image_of_injective S' (Fin.castSucc_injective n)
      have hinter : (S'.image Fin.castSucc ∩ T'.image Fin.castSucc).card = (S' ∩ T').card := by
        rw [← Finset.image_inter S' T' (Fin.castSucc_injective n)]
        exact Finset.card_image_of_injective _ (Fin.castSucc_injective n)
      rw [hScard, hinter]
  rw [hbij]
  have hpow : ((2 : ℝ) ^ (n + 1) * (q : ℝ) ^ m)⁻¹ * 2 = ((2 : ℝ) ^ n * (q : ℝ) ^ m)⁻¹ := by
    rw [pow_succ]
    by_cases hq0 : (q : ℝ) ^ m = 0
    · simp [hq0]
    · field_simp [hq0]
  calc ((2 : ℝ) ^ n * (q : ℝ) ^ m)⁻¹ * _
      = (((2 : ℝ) ^ (n + 1) * (q : ℝ) ^ m)⁻¹ * 2) * _ := by rw [hpow]
    _ = ((2 : ℝ) ^ (n + 1) * (q : ℝ) ^ m)⁻¹ * (2 * _) := by ring

/-- **Theorem 2(b) (`formal_shadow_shortening_rec`, Eq. (15) algebraic identity)**:
For every `n ≥ 1`, `m`, `q`, and `0 ≤ j ≤ n - 1`:
`S_j(n - 1, m, q) = ((n - j) / n) S_j(n, m, q) + ((j + 1) / n) S_{j+1}(n, m, q)`. -/
theorem formal_shadow_shortening_rec (n m q j : ℕ) (hj : j ≤ n) :
    formalShadow n m q j =
      (((n + 1 - j : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * formalShadow (n + 1) m q j +
      (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * formalShadow (n + 1) m q (j + 1) := by
  -- Express formalShadow n m q j = C(n, j) * S_{T₀}(n, m, q) for a fixed j-subset T₀!
  obtain ⟨T0, _, hT0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := j) (by
    rw [Finset.card_univ, Fintype.card_fin]; exact hj)
  have hS_n : formalShadow n m q j = (n.choose j : ℝ) * formalShadowT n m q T0 := by
    simp only [formalShadow]
    trans ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard j, formalShadowT n m q T0
    · exact Finset.sum_congr rfl fun T hT =>
        formalShadowT_eq_of_card_eq ((Finset.mem_powersetCard.mp hT).2.trans hT0.symm)
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let T1 : Finset (Fin (n + 1)) := T0.image Fin.castSucc
  have hT1 : T1.card = j := by
    rw [Finset.card_image_of_injective T0 (Fin.castSucc_injective n), hT0]
  have hnot_last : Fin.last n ∉ T1 := by
    intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    exact Fin.castSucc_ne_last i hi
  let T2 : Finset (Fin (n + 1)) := insert (Fin.last n) T1
  have hT2 : T2.card = j + 1 := by rw [Finset.card_insert_of_notMem hnot_last, hT1]
  have hS_n1_j : formalShadow (n + 1) m q j = ((n + 1).choose j : ℝ) * formalShadowT (n + 1) m q T1 := by
    simp only [formalShadow]
    trans ∑ _T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard j, formalShadowT (n + 1) m q T1
    · exact Finset.sum_congr rfl fun T hT =>
        formalShadowT_eq_of_card_eq ((Finset.mem_powersetCard.mp hT).2.trans hT1.symm)
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_n1_j1 : formalShadow (n + 1) m q (j + 1) = ((n + 1).choose (j + 1) : ℝ) * formalShadowT (n + 1) m q T2 := by
    simp only [formalShadow]
    trans ∑ _T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (j + 1), formalShadowT (n + 1) m q T2
    · exact Finset.sum_congr rfl fun T hT =>
        formalShadowT_eq_of_card_eq ((Finset.mem_powersetCard.mp hT).2.trans hT2.symm)
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hS_n, hS_n1_j, hS_n1_j1, formalShadowT_shortening n m q T0]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  -- Binomial identities: (n + 1 - j) * C(n + 1, j) = (n + 1) * C(n, j) and (j + 1) * C(n + 1, j + 1) = (n + 1) * C(n, j)!
  have hb1 : ((n + 1 - j : ℕ) : ℝ) * ((n + 1).choose j : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
    have hnat : (n + 1 - j) * (n + 1).choose j = (n + 1) * n.choose j := by
      have h1 := Nat.choose_succ_right_eq (n + 1) j
      have h2 := Nat.add_one_mul_choose_eq n j
      -- (n + 1 - j) * C(n+1, j) = C(n+1, j+1) * (j + 1) = (n + 1) * C(n, j)!
      have hsub : n + 1 - j = (n + 1) - j := rfl
      have h3 : (n + 1).choose j * (n + 1 - j) = (n + 1).choose (j + 1) * (j + 1) := by linarith
      linarith
    exact_mod_cast hnat
  have hb2 : ((j + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
    have hnat : (j + 1) * (n + 1).choose (j + 1) = (n + 1) * n.choose j := by
      have := Nat.add_one_mul_choose_eq n j; linarith
    exact_mod_cast hnat
  have h1 : (((n + 1 - j : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (((n + 1).choose j : ℝ) * formalShadowT (n + 1) m q T1) =
      (n.choose j : ℝ) * formalShadowT (n + 1) m q T1 := by
    calc _ = (((n + 1 - j : ℕ) : ℝ) * ((n + 1).choose j : ℝ)) / ((n + 1 : ℕ) : ℝ) * formalShadowT (n + 1) m q T1 := by ring
      _ = (((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ)) / ((n + 1 : ℕ) : ℝ) * formalShadowT (n + 1) m q T1 := by rw [hb1]
      _ = _ := by field_simp [hn1]
  have h2 : (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (((n + 1).choose (j + 1) : ℝ) * formalShadowT (n + 1) m q T2) =
      (n.choose j : ℝ) * formalShadowT (n + 1) m q T2 := by
    calc _ = (((j + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ)) / ((n + 1 : ℕ) : ℝ) * formalShadowT (n + 1) m q T2 := by ring
      _ = (((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ)) / ((n + 1 : ℕ) : ℝ) * formalShadowT (n + 1) m q T2 := by rw [hb2]
      _ = _ := by field_simp [hn1]
  rw [h1, h2]; ring

/-! ### Part 2B: Operator-Level Rains Shadow & Haar-Averaged Closure (Theorem 2(b), Eq. (15)) -/

section OperatorShadow

open scoped Matrix

/-- Single-qudit symmetric (`s = 1`) / antisymmetric (`s = -1`) projector
`Π^± = (I ± SWAP) / 2` on `ℂ^q ⊗ ℂ^q`. -/
noncomputable def siteSymmProj (q : ℕ) (s : ℝ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun a b =>
    (2 : ℂ)⁻¹ * ((if a.1 = b.1 ∧ a.2 = b.2 then 1 else 0) +
      (s : ℂ) * (if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0))

lemma siteSymmProj_herm (q : ℕ) (s : ℝ) : (siteSymmProj q s)ᴴ = siteSymmProj q s := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.conjTranspose_apply, siteSymmProj, Matrix.of_apply, star_mul', star_add,
    star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofNat]
  congr 1
  by_cases h1 : b₁ = a₁ ∧ b₂ = a₂ <;> by_cases h2 : b₁ = a₂ ∧ b₂ = a₁ <;>
    simp [h1, h2, eq_comm, and_comm]

lemma siteSymmProj_idem (q : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    siteSymmProj q s * siteSymmProj q s = siteSymmProj q s := by
  have hs2 : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, siteSymmProj, Matrix.of_apply, Fintype.sum_prod_type]
  have hterm : ∀ c₁ c₂ : Fin q,
      (2 : ℂ)⁻¹ * ((if a₁ = c₁ ∧ a₂ = c₂ then (1 : ℂ) else 0) +
        (s : ℂ) * if a₁ = c₂ ∧ a₂ = c₁ then 1 else 0) *
      ((2 : ℂ)⁻¹ * ((if c₁ = b₁ ∧ c₂ = b₂ then 1 else 0) +
        (s : ℂ) * if c₁ = b₂ ∧ c₂ = b₁ then 1 else 0)) =
      (4 : ℂ)⁻¹ *
        ((if c₁ = a₁ ∧ c₂ = a₂ then
            (if a₁ = b₁ ∧ a₂ = b₂ then (1 : ℂ) else 0) + (s : ℂ) * if a₁ = b₂ ∧ a₂ = b₁ then 1 else 0
          else 0) +
         (if c₁ = a₂ ∧ c₂ = a₁ then
            (s : ℂ) * (if a₂ = b₁ ∧ a₁ = b₂ then (1 : ℂ) else 0) +
            (s : ℂ) * (s : ℂ) * if a₂ = b₂ ∧ a₁ = b₁ then 1 else 0
          else 0)) := by
    intro c₁ c₂
    by_cases h1 : a₁ = c₁ ∧ a₂ = c₂ <;> by_cases h2 : a₁ = c₂ ∧ a₂ = c₁
    · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨h12, _⟩
      simp only [h12, true_and, and_self, ↓reduceIte]; ring
    · rcases h1 with ⟨rfl, rfl⟩
      have h12 : a₁ ≠ a₂ := fun h => h2 ⟨h, h.symm⟩
      simp only [and_self, ↓reduceIte, h2, h12, h12.symm, eq_comm, and_comm]; ring
    · rcases h2 with ⟨rfl, rfl⟩
      have h12 : a₁ ≠ a₂ := fun h => h1 ⟨h, h.symm⟩
      simp only [and_self, ↓reduceIte, h1, h12, h12.symm, eq_comm, and_comm]; ring
    · have h1' : ¬(c₁ = a₁ ∧ c₂ = a₂) := fun ⟨p, q⟩ => h1 ⟨p.symm, q.symm⟩
      have h2' : ¬(c₁ = a₂ ∧ c₂ = a₁) := fun ⟨p, q⟩ => h2 ⟨q.symm, p.symm⟩
      simp [h1, h2, h1', h2']
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum1 : ∑ c₁ : Fin q, ∑ c₂ : Fin q,
      (if c₁ = a₁ ∧ c₂ = a₂ then
        (if a₁ = b₁ ∧ a₂ = b₂ then (1 : ℂ) else 0) + (s : ℂ) * if a₁ = b₂ ∧ a₂ = b₁ then 1 else 0
      else 0) =
      (if a₁ = b₁ ∧ a₂ = b₂ then (1 : ℂ) else 0) + (s : ℂ) * if a₁ = b₂ ∧ a₂ = b₁ then 1 else 0 := by
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single a₂]
      · simp
      · intro c₂ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a₂) h
    · intro c₁ _ hne; exact Finset.sum_eq_zero fun c₂ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  have hsum2 : ∑ c₁ : Fin q, ∑ c₂ : Fin q,
      (if c₁ = a₂ ∧ c₂ = a₁ then
        (s : ℂ) * (if a₂ = b₁ ∧ a₁ = b₂ then (1 : ℂ) else 0) +
        (s : ℂ) * (s : ℂ) * if a₂ = b₂ ∧ a₁ = b₁ then 1 else 0
      else 0) =
      (s : ℂ) * (if a₂ = b₁ ∧ a₁ = b₂ then (1 : ℂ) else 0) +
      (s : ℂ) * (s : ℂ) * if a₂ = b₂ ∧ a₁ = b₁ then 1 else 0 := by
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single a₁]
      · simp
      · intro c₂ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    · intro c₁ _ hne; exact Finset.sum_eq_zero fun c₂ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ a₂) h
  rw [hsum1, hsum2, hs2]
  by_cases h1 : a₁ = b₁ ∧ a₂ = b₂ <;> by_cases h2 : a₁ = b₂ ∧ a₂ = b₁ <;>
    simp only [h1, h2, ↓reduceIte, and_comm] <;> ring

/-- Two-copy tensor square `P ⊗ P` on `(ℂ^q)^{⊗ n} ⊗ (ℂ^q)^{⊗ n}`. -/
noncomputable def opTensor2 {n q : ℕ} (P : Op n q) :
    Matrix (QConfig n q × QConfig n q) (QConfig n q × QConfig n q) ℂ :=
  Matrix.of fun x y => P x.1 y.1 * P x.2 y.2

lemma opTensor2_herm {n q : ℕ} {P : Op n q} (hH : Pᴴ = P) :
    (opTensor2 P)ᴴ = opTensor2 P := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.conjTranspose_apply, opTensor2, Matrix.of_apply, star_mul']
  have h1 := congr_fun (congr_fun hH x₁) y₁
  have h2 := congr_fun (congr_fun hH x₂) y₂
  simp only [Matrix.conjTranspose_apply] at h1 h2
  rw [h1, h2]

lemma opTensor2_idem {n q : ℕ} {P : Op n q} (hI : P * P = P) :
    opTensor2 P * opTensor2 P = opTensor2 P := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.mul_apply, opTensor2, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 := congr_fun (congr_fun hI x₁) y₁
  have h2 := congr_fun (congr_fun hI x₂) y₂
  simp only [Matrix.mul_apply] at h1 h2
  rw [← h1, ← h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₂ _ => by ring

/-- `n`-qudit Rains shadow projector `Π_T = ⨂_{k ∈ T} Π⁻_k ⊗ ⨂_{k ∉ T} Π⁺_k`. -/
noncomputable def rainsProj (n q : ℕ) (T : Finset (Fin n)) :
    Matrix (QConfig n q × QConfig n q) (QConfig n q × QConfig n q) ℂ :=
  Matrix.of fun x y =>
    ∏ k : Fin n, siteSymmProj q (if k ∈ T then -1 else 1) (x.1 k, x.2 k) (y.1 k, y.2 k)

lemma rainsProj_herm (n q : ℕ) (T : Finset (Fin n)) :
    (rainsProj n q T)ᴴ = rainsProj n q T := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.conjTranspose_apply, rainsProj, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun (siteSymmProj_herm q (if k ∈ T then -1 else 1)) (x₁ k, x₂ k)) (y₁ k, y₂ k)
  simpa [Matrix.conjTranspose_apply] using h

lemma rainsProj_idem (n q : ℕ) (T : Finset (Fin n)) :
    rainsProj n q T * rainsProj n q T = rainsProj n q T := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.mul_apply, rainsProj, Matrix.of_apply, ← Finset.prod_mul_distrib]
  let eProd : (Fin n → Fin q × Fin q) ≃ (QConfig n q × QConfig n q) :=
    { toFun := fun f => (fun k => (f k).1, fun k => (f k).2)
      invFun := fun p k => (p.1 k, p.2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eProd]
  dsimp only [eProd, Equiv.coe_fn_mk]
  rw [← Fintype.prod_sum (fun (k : Fin n) (z : Fin q × Fin q) =>
    siteSymmProj q (if k ∈ T then -1 else 1) (x₁ k, x₂ k) z *
    siteSymmProj q (if k ∈ T then -1 else 1) z (y₁ k, y₂ k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun (siteSymmProj_idem q (if k ∈ T then -1 else 1)
    (by split_ifs <;> simp)) (x₁ k, x₂ k)) (y₁ k, y₂ k)
  simpa [Matrix.mul_apply] using h

/-- Operator-level subset Rains shadow `S_T(P) := K⁻² Re Tr((P ⊗ P) Π_T)`. -/
noncomputable def opShadowT {n q : ℕ} (K : ℕ) (P : Op n q) (T : Finset (Fin n)) : ℝ :=
  ((K : ℝ) ^ 2)⁻¹ * ((opTensor2 P * rainsProj n q T).trace).re

/-- Operator-level weight-`j` Rains shadow `S_j(P) := ∑_{|T| = j} S_T(P)`. -/
noncomputable def opShadow {n q : ℕ} (K : ℕ) (P : Op n q) (j : ℕ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j, opShadowT K P T

/-- Positivity of the operator-level subset Rains shadow for every Hermitian projector `P`. -/
theorem opShadowT_nonneg {n q : ℕ} (K : ℕ) {P : Op n q} (hH : Pᴴ = P) (hI : P * P = P)
    (T : Finset (Fin n)) : 0 ≤ opShadowT K P T := by
  simp only [opShadowT]
  apply mul_nonneg (by positivity)
  rw [trace_T_proj_mul_eq_normSq (opTensor2_herm hH) (opTensor2_idem hI)
    (rainsProj_herm n q T) (rainsProj_idem n q T)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  rw [mul_comm]; exact normSqC_nonneg _

/-- Positivity of the operator-level weight-`j` Rains shadow for every Hermitian projector `P`. -/
theorem opShadow_nonneg {n q : ℕ} (K : ℕ) {P : Op n q} (hH : Pᴴ = P) (hI : P * P = P) (j : ℕ) :
    0 ≤ opShadow K P j :=
  Finset.sum_nonneg fun T _ => opShadowT_nonneg K hH hI T

/-- Exact expansion of `Tr((P ⊗ P) Π_T)` into subset purities `Tr((Tr_{Sᶜ} P)²)`:
`Tr((P ⊗ P) Π_T) = 2⁻ⁿ ∑_{S ⊆ [n]} (-1)^{|S ∩ T|} Tr((Tr_{Sᶜ} P)²)`. -/
theorem trace_opTensor2_rainsProj_eq {n q : ℕ} (P : Op n q) (T : Finset (Fin n)) :
    (opTensor2 P * rainsProj n q T).trace =
      (2 : ℂ)⁻¹ ^ n * ∑ S : Finset (Fin n),
        (-1 : ℂ) ^ (S ∩ T).card * (partialTrace Sᶜ P * partialTrace Sᶜ P).trace := by
  -- Expand ∏_k ((δ_I + s_k δ_SWAP)/2) using Finset.prod_add
  have hexp : ∀ x y : QConfig n q × QConfig n q,
      rainsProj n q T x y =
      (2 : ℂ)⁻¹ ^ n * ∑ S : Finset (Fin n),
        (-1 : ℂ) ^ (S ∩ T).card *
        (∏ k ∈ S, if x.1 k = y.2 k ∧ x.2 k = y.1 k then (1 : ℂ) else 0) *
        (∏ k ∈ Sᶜ, if x.1 k = y.1 k ∧ x.2 k = y.2 k then (1 : ℂ) else 0) := by
    intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [rainsProj, Matrix.of_apply, siteSymmProj]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hcomm : ∏ k : Fin n,
        ((if x₁ k = y₁ k ∧ x₂ k = y₂ k then (1 : ℂ) else 0) +
          ((if k ∈ T then (-1 : ℝ) else 1 : ℝ) : ℂ) * (if x₁ k = y₂ k ∧ x₂ k = y₁ k then 1 else 0)) =
        ∏ k : Fin n,
          (((if k ∈ T then (-1 : ℝ) else 1 : ℝ) : ℂ) * (if x₁ k = y₂ k ∧ x₂ k = y₁ k then 1 else 0) +
            (if x₁ k = y₁ k ∧ x₂ k = y₂ k then (1 : ℂ) else 0)) :=
      Finset.prod_congr rfl fun k _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS : ∏ k ∈ S, ((if k ∈ T then (-1 : ℝ) else 1 : ℝ) : ℂ) *
          (if x₁ k = y₂ k ∧ x₂ k = y₁ k then (1 : ℂ) else 0) =
        (-1 : ℂ) ^ (S ∩ T).card * ∏ k ∈ S, (if x₁ k = y₂ k ∧ x₂ k = y₁ k then (1 : ℂ) else 0) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      have hsign : ∏ k ∈ S, ((if k ∈ T then (-1 : ℝ) else 1 : ℝ) : ℂ) =
          ∏ k ∈ S ∩ T, (-1 : ℂ) := by
        have hcast : ∀ k ∈ S, ((if k ∈ T then (-1 : ℝ) else 1 : ℝ) : ℂ) = if k ∈ T then (-1 : ℂ) else 1 :=
          fun k _ => by split_ifs <;> simp
        rw [Finset.prod_congr rfl hcast, ← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext k; simp [Finset.mem_inter]
      rw [hsign, Finset.prod_const]
    have hSc : Finset.univ \ S = Sᶜ := by ext k; simp
    rw [hSc, hS]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hexp]
  -- Move (2⁻¹)^n outside and swap sums over x, y and S
  have hswap : ∑ x : QConfig n q × QConfig n q, ∑ y : QConfig n q × QConfig n q,
      opTensor2 P x y *
        ((2 : ℂ)⁻¹ ^ n * ∑ S : Finset (Fin n),
          (-1 : ℂ) ^ (S ∩ T).card *
          (∏ k ∈ S, if y.1 k = x.2 k ∧ y.2 k = x.1 k then (1 : ℂ) else 0) *
          (∏ k ∈ Sᶜ, if y.1 k = x.1 k ∧ y.2 k = x.2 k then (1 : ℂ) else 0)) =
      (2 : ℂ)⁻¹ ^ n * ∑ S : Finset (Fin n), (-1 : ℂ) ^ (S ∩ T).card *
        ∑ x : QConfig n q × QConfig n q, ∑ y : QConfig n q × QConfig n q,
          opTensor2 P x y *
          (∏ k ∈ S, if y.1 k = x.2 k ∧ y.2 k = x.1 k then (1 : ℂ) else 0) *
          (∏ k ∈ Sᶜ, if y.1 k = x.1 k ∧ y.2 k = x.2 k then (1 : ℂ) else 0) := by
    simp_rw [← mul_assoc, mul_comm (opTensor2 P _ _) ((2 : ℂ)⁻¹ ^ n), mul_assoc, ← Finset.mul_sum]
    congr 1
    trans ∑ x : QConfig n q × QConfig n q, ∑ S : Finset (Fin n), ∑ y : QConfig n q × QConfig n q,
        (-1 : ℂ) ^ (S ∩ T).card *
          (opTensor2 P x y *
          (∏ k ∈ S, if y.1 k = x.2 k ∧ y.2 k = x.1 k then (1 : ℂ) else 0) *
          (∏ k ∈ Sᶜ, if y.1 k = x.1 k ∧ y.2 k = x.2 k then (1 : ℂ) else 0))
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun y _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
  rw [hswap]
  refine congr_arg (((2 : ℂ)⁻¹ ^ n) * ·) ?_
  refine Finset.sum_congr rfl fun S _ => ?_
  refine congr_arg (((-1 : ℂ) ^ (S ∩ T).card) * ·) ?_
  -- Show ∑ x y, P x.1 y.1 * P x.2 y.2 * δ_{SWAP_S}(y, x) = Tr((Tr_{Sᶜ} P)²)
  let eG : (SubConfig S q × SubConfig Sᶜ q) ≃ QConfig n q :=
    { toFun := fun p => glueConfig S p.1 p.2
      invFun := fun x => (fun i => x i.1, fun i => x i.1)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp [glueConfig, i.2])
        (funext fun i => by simp [glueConfig, Finset.mem_compl.mp i.2])
      right_inv := fun x => funext fun i => by by_cases hi : i ∈ S <;> simp [glueConfig, hi] }
  let eG2 : ((SubConfig S q × SubConfig Sᶜ q) × (SubConfig S q × SubConfig Sᶜ q)) ≃
      (QConfig n q × QConfig n q) := Equiv.prodCongr eG eG
  rw [← Equiv.sum_comp eG2]
  simp_rw [← Equiv.sum_comp eG2]
  -- Collapse y to the unique match y.1 = glue(x₂_S, x₁_{Sᶜ}), y.2 = glue(x₁_S, x₂_{Sᶜ})!
  have hinner : ∀ x : (SubConfig S q × SubConfig Sᶜ q) × (SubConfig S q × SubConfig Sᶜ q),
      ∑ y : (SubConfig S q × SubConfig Sᶜ q) × (SubConfig S q × SubConfig Sᶜ q),
        opTensor2 P (eG2 x) (eG2 y) *
        (∏ k ∈ S, if (eG2 y).1 k = (eG2 x).2 k ∧ (eG2 y).2 k = (eG2 x).1 k then (1 : ℂ) else 0) *
        (∏ k ∈ Sᶜ, if (eG2 y).1 k = (eG2 x).1 k ∧ (eG2 y).2 k = (eG2 x).2 k then (1 : ℂ) else 0) =
      P (eG x.1) (eG (x.2.1, x.1.2)) * P (eG x.2) (eG (x.1.1, x.2.2)) := by
    intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    rw [Finset.sum_eq_single ((a₂, b₁), (a₁, b₂))]
    · have h1 : ∀ k ∈ S, (eG2 ((a₂, b₁), (a₁, b₂))).1 k = (eG2 ((a₁, b₁), (a₂, b₂))).2 k ∧
          (eG2 ((a₂, b₁), (a₁, b₂))).2 k = (eG2 ((a₁, b₁), (a₂, b₂))).1 k := fun k hk => by
        simp [eG2, eG, glueConfig, hk]
      have h2 : ∀ k ∈ Sᶜ, (eG2 ((a₂, b₁), (a₁, b₂))).1 k = (eG2 ((a₁, b₁), (a₂, b₂))).1 k ∧
          (eG2 ((a₂, b₁), (a₁, b₂))).2 k = (eG2 ((a₁, b₁), (a₂, b₂))).2 k := fun k hk => by
        simp [eG2, eG, glueConfig, Finset.mem_compl.mp hk]
      have hp1 : ∏ k ∈ S, (if (eG2 ((a₂, b₁), (a₁, b₂))).1 k = (eG2 ((a₁, b₁), (a₂, b₂))).2 k ∧
          (eG2 ((a₂, b₁), (a₁, b₂))).2 k = (eG2 ((a₁, b₁), (a₂, b₂))).1 k then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun k hk => if_pos (h1 k hk)
      have hp2 : ∏ k ∈ Sᶜ, (if (eG2 ((a₂, b₁), (a₁, b₂))).1 k = (eG2 ((a₁, b₁), (a₂, b₂))).1 k ∧
          (eG2 ((a₂, b₁), (a₁, b₂))).2 k = (eG2 ((a₁, b₁), (a₂, b₂))).2 k then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun k hk => if_pos (h2 k hk)
      rw [hp1, hp2, mul_one, mul_one]; rfl
    · intro ⟨⟨c₁, d₁⟩, ⟨c₂, d₂⟩⟩ _ hne
      by_cases hS : ∀ k : {k // k ∈ S}, c₁ k = a₂ k ∧ c₂ k = a₁ k
      · have hSc : ¬ ∀ k : {k // k ∈ Sᶜ}, d₁ k = b₁ k ∧ d₂ k = b₂ k := by
          intro hall; apply hne
          exact Prod.ext (Prod.ext (funext fun k => (hS k).1) (funext fun k => (hall k).1))
            (Prod.ext (funext fun k => (hS k).2) (funext fun k => (hall k).2))
        push Not at hSc
        obtain ⟨⟨k, hk⟩, hbad⟩ := hSc
        have hzero : (∏ j ∈ Sᶜ, if (eG2 ((c₁, d₁), (c₂, d₂))).1 j = (eG2 ((a₁, b₁), (a₂, b₂))).1 j ∧
            (eG2 ((c₁, d₁), (c₂, d₂))).2 j = (eG2 ((a₁, b₁), (a₂, b₂))).2 j then (1 : ℂ) else 0) = 0 := by
          refine Finset.prod_eq_zero hk ?_
          rw [if_neg]; rintro ⟨h1, h2⟩
          simp only [eG2, eG, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk,
            glueConfig, Finset.mem_compl.mp hk, ↓reduceDIte] at h1 h2
          exact hbad h1 h2
        rw [hzero, mul_zero]
      · push Not at hS
        obtain ⟨⟨k, hk⟩, hbad⟩ := hS
        have hzero : (∏ j ∈ S, if (eG2 ((c₁, d₁), (c₂, d₂))).1 j = (eG2 ((a₁, b₁), (a₂, b₂))).2 j ∧
            (eG2 ((c₁, d₁), (c₂, d₂))).2 j = (eG2 ((a₁, b₁), (a₂, b₂))).1 j then (1 : ℂ) else 0) = 0 := by
          refine Finset.prod_eq_zero hk ?_
          rw [if_neg]; rintro ⟨h1, h2⟩
          simp only [eG2, eG, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk,
            glueConfig, hk, ↓reduceDIte] at h1 h2
          exact hbad h1 h2
        rw [hzero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  -- Now compare with Tr((Tr_{Sᶜ} P)²)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace, Matrix.of_apply]
  let eCC : SubConfig S q ≃ SubConfig Sᶜᶜ q :=
    { toFun := fun a i => a ⟨i.1, by simpa using i.2⟩
      invFun := fun a i => a ⟨i.1, by simpa using i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hglue : ∀ (a : SubConfig S q) (b : SubConfig Sᶜ q),
      glueConfig Sᶜ b (eCC a) = eG (a, b) := by
    intro a b; ext k; by_cases hk : k ∈ S
    · simp [glueConfig, eG, eCC, hk]
    · simp [glueConfig, eG, eCC, hk]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp eCC]
  trans ∑ a₁ : SubConfig S q, ∑ a₂ : SubConfig S q,
      (∑ b₁ : SubConfig Sᶜ q, P (eG (a₁, b₁)) (eG (a₂, b₁))) *
      (∑ b₂ : SubConfig Sᶜ q, P (eG (a₂, b₂)) (eG (a₁, b₂)))
  · conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    conv_lhs =>
      arg 2; ext a₂
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => by rw [Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a₁ _ => ?_
    conv_rhs => rw [← Equiv.sum_comp eCC]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp_rw [hglue]

/-- Operator-level weight-`j` shadow in terms of Rains unitary enumerators `rainsA'`:
`opShadow K P j = 2⁻ⁿ ∑_{s=0}^n K_j(s; n) * A'_s(P)`. -/
theorem opShadow_eq_sum_rainsA' {n q : ℕ} (K : ℕ) (P : Op n q) (j : ℕ) :
    opShadow K P j =
      (2 : ℝ)⁻¹ ^ n * ∑ s ∈ Finset.range (n + 1), (krawtchouk n s j : ℝ) * rainsA' K P s := by
  simp only [opShadow, opShadowT]
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      ((K : ℝ) ^ 2)⁻¹ * ((opTensor2 P * rainsProj n q T).trace).re =
      (2 : ℝ)⁻¹ ^ n * ((K : ℝ) ^ 2)⁻¹ *
        ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re := by
    intro T _
    rw [trace_opTensor2_rainsProj_eq]
    have h2 : ((2 : ℂ)⁻¹ ^ n) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, complex_re_sum]
    rw [mul_left_comm, mul_assoc]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    have h1 : ((-1 : ℂ) ^ (S ∩ T).card) = (((-1 : ℝ) ^ (S ∩ T).card : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  rw [mul_assoc]
  -- Partition Finset (Fin n) by S.card ∈ range (n + 1)
  have hpart : ∑ S : Finset (Fin n),
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          (-1 : ℝ) ^ (S ∩ T).card * ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re =
      ∑ s ∈ Finset.range (n + 1), (krawtchouk n s j : ℝ) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card)
      (t := Finset.range (n + 1)) (fun S _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = s) =
        (Finset.univ : Finset (Fin n)).powersetCard s := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← Finset.sum_mul, sum_powersetCard_neg_one_inter, (Finset.mem_powersetCard.mp hS).2]
  rw [hpart, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => by simp only [rainsA']; ring

/-- For any QMDS code `P`, the operator-level subset shadow `opShadowT` equals `formalShadowT`! -/
theorem opShadowT_qmds_eq_formalShadowT {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (T : Finset (Fin n)) :
    opShadowT (qmdsK n q d) P T = formalShadowT n (qmdsMc n d) q T := by
  have hKpos : 0 < qmdsK n q d := qmdsK_pos B.hq
  have hK0 : (qmdsK n q d : ℝ) ≠ 0 := by positivity
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  simp only [opShadowT, formalShadowT]
  rw [trace_opTensor2_rainsProj_eq]
  have h2 : ((2 : ℂ)⁻¹ ^ n) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, complex_re_sum]
  -- For each S : Finset (Fin n), compute ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re / K^2 = q^{-mC + ||S| - mC|}!
  have hpurS : ∀ S : Finset (Fin n),
      ((qmdsK n q d : ℝ) ^ 2)⁻¹ * ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re =
      ((q : ℝ) ^ (qmdsMc n d))⁻¹ * (q : ℝ) ^ (Int.natAbs ((S.card : ℤ) - (qmdsMc n d : ℤ))) := by
    intro S
    by_cases hS : S.card ≤ qmdsMc n d
    · have hflat := qmds_flat_marginal hP S hS
      rw [hflat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_one, smul_eq_mul]
      have hcard : Fintype.card (SubConfig Sᶜᶜ q) = q ^ S.card := by simp [SubConfig, Fintype.card_pi]
      rw [hcard]
      have hcast : (((qmdsK n q d : ℂ) / (q : ℂ) ^ S.card) * ((qmdsK n q d : ℂ) / (q : ℂ) ^ S.card) *
          ((q ^ S.card : ℕ) : ℂ)).re =
          ((qmdsK n q d : ℝ) / (q : ℝ) ^ S.card) * ((qmdsK n q d : ℝ) / (q : ℝ) ^ S.card) * (q : ℝ) ^ S.card := by
        have h : ((qmdsK n q d : ℂ) / (q : ℂ) ^ S.card) * ((qmdsK n q d : ℂ) / (q : ℂ) ^ S.card) *
            ((q ^ S.card : ℕ) : ℂ) =
            ((((qmdsK n q d : ℝ) / (q : ℝ) ^ S.card) * ((qmdsK n q d : ℝ) / (q : ℝ) ^ S.card) * (q : ℝ) ^ S.card : ℝ) : ℂ) := by
          push_cast; rfl
        rw [h, Complex.ofReal_re]
      rw [hcast]
      have habs : Int.natAbs ((S.card : ℤ) - (qmdsMc n d : ℤ)) = qmdsMc n d - S.card := by omega
      rw [habs]
      have hqpow : (q : ℝ) ^ qmdsMc n d = (q : ℝ) ^ (qmdsMc n d - S.card) * (q : ℝ) ^ S.card := by
        rw [← pow_add, show qmdsMc n d - S.card + S.card = qmdsMc n d by omega]
      rw [hqpow]
      field_simp [hK0, pow_ne_zero _ hq0]
    · -- |S| > m_C implies |Sᶜ| ≤ d - 1, so liftedReduced Sᶜ P is a projector of trace K Q^{|Sᶜ|}!
      have hSc : Sᶜ.card ≤ d - 1 := by
        rw [Finset.card_compl, Fintype.card_fin]
        dsimp [qmdsMc] at hS; have := hP.hd; omega
      obtain ⟨_, hPidem, hPtr⟩ := qmds_twirl_proj hP Sᶜ hSc
      -- From trace_liftedReduced_mul: q^{|Sᶜ|} Tr((Tr_{Sᶜ} P)²) = Tr(Π_{Sᶜ} * P) = Tr(P) = K!
      -- Wait: Π_{Sᶜ} * P = q^{|Sᶜ|} (Tr_{Sᶜ} P ⊗ I) * P, and Tr(Π_{Sᶜ}²) = Tr(Π_{Sᶜ}) = K Q^{|Sᶜ|} = q^{2|Sᶜ|} * q^{|Sᶜ|} Tr((Tr_{Sᶜ} P)²) / q^{|Sᶜ|}!
      -- Even simpler: trace_liftedReduced_mul Sᶜ P gives Tr(Π_{Sᶜ} * P) = q^{|Sᶜ|} Tr((Tr_{Sᶜ} P)²),
      -- while Tr(Π_{Sᶜ} * P) = ∑_{supp(α) ⊆ Sᶜ} Tr(E_α P E_αᴴ P) = K (since B_1 = ... = B_{d-1} = 0)!
      have hswap := subset_swap_B B S P
      have hB0 := (qmds_purity hP).2
      have hLHS : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Sᶜ),
          (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re = (qmdsK n q d : ℝ) := by
        let α0 : BasisIdx n q := fun _ => ⟨0, by nlinarith [B.hq]⟩
        rw [Finset.sum_eq_single α0]
        · rw [tensorOp_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hP.idem, hP.trace_eq,
            Complex.natCast_re]; rfl
        · intro α hα hne
          have hwt_pos : 1 ≤ opWt α := by
            have : opSupp α ≠ ∅ := by
              intro hemp; apply hne; ext i
              have : i ∉ opSupp α := hemp ▸ Finset.notMem_empty i
              simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
              exact this
            exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr this)
          have hwt_le : opWt α ≤ d - 1 := (Finset.card_le_card (Finset.mem_filter.mp hα).2).trans hSc
          have hBj := hB0 (opWt α) hwt_pos hwt_le
          simp only [SL_B] at hBj
          have hsum0 : ∑ β ∈ Finset.univ.filter (fun β : BasisIdx n q => opWt β = opWt α),
              (tensorOp B β * P * (tensorOp B β)ᴴ * P).trace.re = 0 :=
            (mul_eq_zero.mp hBj).resolve_left (inv_ne_zero hK0)
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => trace_EPEhP_re_nonneg hP.herm hP.idem)).mp
            hsum0 α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [opSupp, α0]⟩) h
      have hre := congr_arg Complex.re hswap
      simp only [complex_re_sum] at hre
      rw [hLHS] at hre
      have hqre : ((q : ℂ) ^ (n - S.card)).re = (q : ℝ) ^ (n - S.card) := by norm_cast
      have hqim : ((q : ℂ) ^ (n - S.card)).im = 0 := by norm_cast
      rw [Complex.mul_re, hqre, hqim, zero_mul, sub_zero] at hre
      have htr_val : ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re =
          (qmdsK n q d : ℝ) / (q : ℝ) ^ (n - S.card) := by
        field_simp [pow_ne_zero _ hq0]; linarith
      rw [htr_val]
      have habs : Int.natAbs ((S.card : ℤ) - (qmdsMc n d : ℤ)) = S.card - qmdsMc n d := by omega
      rw [habs]
      have hSle : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hexp : n + 2 - 2 * d + (n - S.card) + (S.card - qmdsMc n d) = qmdsMc n d := by
        dsimp [qmdsMc] at hS ⊢; have := hP.hd; have := hP.hn; omega
      simp only [qmdsK, Nat.cast_pow]
      have hpow : (q : ℝ) ^ (n + 2 - 2 * d) * (q : ℝ) ^ (n - S.card) * (q : ℝ) ^ (S.card - qmdsMc n d) =
          (q : ℝ) ^ (qmdsMc n d) := by
        rw [← pow_add, ← pow_add, hexp]
      rw [← hpow]
      field_simp [pow_ne_zero _ hq0]
  conv_lhs => rw [mul_left_comm, Finset.mul_sum]
  conv_rhs => rw [mul_inv, ← inv_pow, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : ((-1 : ℂ) ^ (S ∩ T).card) = (((-1 : ℝ) ^ (S ∩ T).card : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hp := hpurS S
  calc ((qmdsK n q d : ℝ) ^ 2)⁻¹ * ((-1 : ℝ) ^ (S ∩ T).card * ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re)
      = (-1 : ℝ) ^ (S ∩ T).card * (((qmdsK n q d : ℝ) ^ 2)⁻¹ * ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re) := by ring
    _ = (-1 : ℝ) ^ (S ∩ T).card * (((q : ℝ) ^ qmdsMc n d)⁻¹ * (q : ℝ) ^ Int.natAbs ((S.card : ℤ) - (qmdsMc n d : ℤ))) := by rw [hp]
    _ = _ := by ring

/-- For any QMDS code `P`, the operator-level weight-`j` shadow `opShadow` equals `formalShadow`! -/
theorem opShadow_qmds_eq_formalShadow {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (j : ℕ) :
    opShadow (qmdsK n q d) P j = formalShadow n (qmdsMc n d) q j :=
  Finset.sum_congr rfl fun T _ => opShadowT_qmds_eq_formalShadowT hP T

/-- **Theorem 2(b) (`thm:shadow`, Eq. (15) first identity — Operator-Level Shortening Closure)**:
For any `((n + 1, K, d))_q` QMDS code `P` (`d ≥ 2`), every site `i : Fin (n + 1)`, and
`P^{(i)} := shortenedOp {i} e P = q Tr_i(P)` (rank `qK`),
`S_j(P^{(i)}) = ((n + 1 - j)/(n + 1)) S_j(P) + ((j + 1)/(n + 1)) S_{j+1}(P)` for all `0 ≤ j ≤ n`. -/
theorem opShadow_shortening_eq {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op (n + 1) q}
    (hP : IsQMDSCode (n + 1) q d B P) (hd : 2 ≤ d)
    (i : Fin (n + 1)) (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (j : ℕ) (hj : j ≤ n) :
    let e' : Fin ((n + 1) - ({i} : Finset (Fin (n + 1))).card) ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ} :=
      e
    opShadow (qmdsK n q (d - 1)) (shortenedOp {i} e' P) j =
      (((n + 1 - j : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * opShadow (qmdsK (n + 1) q d) P j +
      (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * opShadow (qmdsK (n + 1) q d) P (j + 1) := by
  intro e'
  have hcard1 : ({i} : Finset (Fin (n + 1))).card = 1 := Finset.card_singleton i
  by_cases hd2 : d = 2
  · -- At d = 2, m_C = n, so Tr_i(P) = (K / q^n) I_n = q⁻¹ I_n and P^{(i)} = I_n!
    subst hd2
    have hflat := qmds_flat_marginal hP ({i}ᶜ) (by
      rw [Finset.card_compl, Fintype.card_fin, hcard1]; dsimp [qmdsMc]; omega)
    have hP1 : shortenedOp {i} e' P = 1 := by
      ext x y
      simp only [shortenedOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply, hcard1, pow_one]
      have hflat' : partialTrace {i} P (fun k => x (e'.symm k)) (fun k => y (e'.symm k)) =
          ((qmdsK (n + 1) q 2 : ℂ) / (q : ℂ) ^ ({i}ᶜ : Finset (Fin (n + 1))).card) *
          (if (fun k => x (e'.symm k)) = (fun k => y (e'.symm k)) then 1 else 0) := by
        have hcc : ({i}ᶜ : Finset (Fin (n + 1)))ᶜ = {i} := compl_compl _
        have := congr_fun (congr_fun (hcc ▸ hflat) (fun k => x (e'.symm k))) (fun k => y (e'.symm k))
        simpa [Matrix.smul_apply, Matrix.one_apply] using this
      rw [hflat']
      have hcardc : ({i}ᶜ : Finset (Fin (n + 1))).card = n := by
        rw [Finset.card_compl, Fintype.card_fin, hcard1]; omega
      have hK2 : qmdsK (n + 1) q 2 = q ^ (n - 1) := by
        dsimp [qmdsK]; congr 1
      have hq0C : (q : ℂ) ≠ 0 := by have := B.hq; exact_mod_cast (by omega : q ≠ 0)
      have hcoeff : (q : ℂ) * ((qmdsK (n + 1) q 2 : ℂ) / (q : ℂ) ^ ({i}ᶜ : Finset (Fin (n + 1))).card) = 1 := by
        rw [hK2, hcardc, Nat.cast_pow]
        have hn1 : 1 ≤ n := by have := hP.hn; omega
        have hpow : (q : ℂ) ^ n = (q : ℂ) * (q : ℂ) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]; field_simp [hq0C, pow_ne_zero _ hq0C]
      have hiff : ((fun k => x (e'.symm k)) = (fun k => y (e'.symm k))) ↔ x = y := by
        constructor
        · intro h; funext k; have := congr_fun h (e' k); simpa using this
        · rintro rfl; rfl
      rw [← mul_assoc, hcoeff, one_mul]
      by_cases hxy : x = y
      · simp [hxy, hiff]
      · simp [hxy, hiff]
    have hK1 : qmdsK n q 1 = q ^ n := by dsimp [qmdsK]; congr 1
    have hshadow1 : opShadow (qmdsK n q 1) (shortenedOp {i} e' P) j = formalShadow n n q j := by
      -- For P' = 1 and K' = q^n, every partial trace Tr_{Sᶜ}(1) = q^{n - |S|} I_S has Tr((Tr_{Sᶜ} 1)²) = q^{2n - |S|}!
      rw [hP1, opShadow_eq_sum_rainsA', formalShadow_eq_cast]
      have hrA : ∀ s ∈ Finset.range (n + 1),
          rainsA' (qmdsK n q 1) (1 : Op n q) s = (n.choose s : ℝ) * (q : ℝ) ^ (n - s) / (q : ℝ) ^ n := by
        intro s hs
        rw [Finset.mem_range] at hs
        simp only [rainsA', hK1, Nat.cast_pow]
        have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ((partialTrace Sᶜ (1 : Op n q) * partialTrace Sᶜ (1 : Op n q)).trace).re =
            (q : ℝ) ^ (2 * n - s) := by
          intro S hS
          have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
          have hpt : partialTrace Sᶜ (1 : Op n q) = ((q : ℂ) ^ (n - s)) • 1 := by
            ext a b
            simp only [partialTrace, Matrix.of_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
            by_cases hab : a = b
            · subst hab
              rw [if_pos rfl, mul_one]
              have hall : ∀ z : SubConfig Sᶜ q, (if glueConfig Sᶜ z a = glueConfig Sᶜ z a then (1 : ℂ) else 0) = 1 :=
                fun _ => if_pos rfl
              simp [hall, SubConfig, Fintype.card_pi, hSc]
            · rw [if_neg hab, mul_zero]
              refine Finset.sum_eq_zero fun z _ => if_neg fun h => hab ?_
              funext k; have := congr_fun h k.1
              simpa [glueConfig, Finset.mem_compl.mp k.2] using this
          rw [hpt, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.trace_smul,
            Matrix.trace_one, smul_eq_mul]
          have hcard : Fintype.card (SubConfig Sᶜᶜ q) = q ^ s := by
            simp [SubConfig, Fintype.card_pi, hSc]
          rw [hcard]
          have hc : ((q : ℂ) ^ (n - s) * (q : ℂ) ^ (n - s) * ((q ^ s : ℕ) : ℂ)) =
              (((q : ℝ) ^ (2 * n - s) : ℝ) : ℂ) := by
            push_cast; rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hc, Complex.ofReal_re]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
        have hpow : (q : ℝ) ^ (2 * n - s) = (q : ℝ) ^ n * (q : ℝ) ^ (n - s) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [pow_ne_zero _ hq0]
      rw [hcard1, Nat.add_sub_cancel]
      have hsum_congr : ∑ s ∈ Finset.range (n + 1), (krawtchouk n s j : ℝ) * rainsA' (qmdsK n q 1) (1 : Op n q) s =
          ∑ s ∈ Finset.range (n + 1), (krawtchouk n s j : ℝ) * ((n.choose s : ℝ) * (q : ℝ) ^ (n - s) / (q : ℝ) ^ n) :=
        Finset.sum_congr rfl fun s hs => by rw [hrA s hs]
      rw [hsum_congr]
      simp only [formalShadowQ, scaledShadowInt, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_sum, Rat.cast_intCast, Int.cast_sum,
        Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [div_eq_inv_mul, mul_inv, ← inv_pow, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have hsn : s ≤ n := Nat.lt_succ_iff.mp hs
      have habs : Int.natAbs ((s : ℤ) - (n : ℤ)) = n - s := by
        rw [← Int.natAbs_neg, neg_sub, ← Int.ofNat_sub hsn, Int.natAbs_natCast]
      rw [habs]; ring
    have hmc2 : qmdsMc (n + 1) 2 = n := by dsimp [qmdsMc]; have := hP.hn; omega
    rw [opShadow_qmds_eq_formalShadow hP j, opShadow_qmds_eq_formalShadow hP (j + 1), hmc2]
    have hsh1' : opShadow (qmdsK n q (2 - 1)) (shortenedOp {i} e' P) j = formalShadow n n q j := hshadow1
    rw [hsh1']
    exact formal_shadow_shortening_rec n n q j hj
  · -- d ≥ 3: directly apply qmds_shortening!
    have hsh := (qmds_shortening hP hd {i} (by rw [hcard1]; omega) e').1
    have hmc_eq : qmdsMc (n + 1 - ({i} : Finset (Fin (n + 1))).card) (d - ({i} : Finset (Fin (n + 1))).card) =
        qmdsMc (n + 1) d := by rw [hcard1]; dsimp [qmdsMc]; have := hP.hn; omega
    have hK_eq : qmdsK (n + 1 - ({i} : Finset (Fin (n + 1))).card) q (d - ({i} : Finset (Fin (n + 1))).card) =
        qmdsK n q (d - 1) := by rw [hcard1, Nat.add_sub_cancel]
    rw [← hK_eq, opShadow_qmds_eq_formalShadow hsh j, hmc_eq,
        opShadow_qmds_eq_formalShadow hP j, opShadow_qmds_eq_formalShadow hP (j + 1)]
    rw [hcard1, Nat.add_sub_cancel]
    exact formal_shadow_shortening_rec n (qmdsMc (n + 1) d) q j hj

/-- Single-site pure projection `P_v := q ⟨v|_i P |v⟩_i` transported onto `Fin n` via `e`. -/
noncomputable def oneSiteProj {n q : ℕ} (i : Fin (n + 1))
    (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (v : Fin q → ℂ) (P : Op (n + 1) q) : Op n q :=
  (q : ℂ) • Matrix.of fun x y =>
    ∑ a : Fin q, ∑ b : Fin q,
      star (v a) * v b *
        P (glueConfig {i} (fun _ => a) (fun k => x (e.symm k)))
          (glueConfig {i} (fun _ => b) (fun k => y (e.symm k)))

/-- Exact Haar 2nd-moment characterization (unitary 2-design on `S(ℂ^q)`):
`𝔼_{v ~ Haar}[(|v⟩⟨v|)^{⊗ 2}] = (2 / (q(q + 1))) Π⁺`. -/
def IsHaar2Design {q : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → Fin q → ℂ) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Fin q,
    ∑ α : ι, (w α : ℂ) * (v α a₁ * star (v α b₁) * (v α a₂ * star (v α b₂))) =
      ((2 : ℂ) / ((q : ℂ) * ((q : ℂ) + 1))) * siteSymmProj q 1 (a₁, a₂) (b₁, b₂)

set_option maxHeartbeats 800000 in
/-- **Theorem 2(b) (`thm:shadow`, Eq. (15) second identity — Haar-Averaged Pure-Projection Closure)**:
For any `((n + 1, K, d))_q` QMDS code `P` (`d ≥ 2`), every site `i : Fin (n + 1)`, and any
Haar 2-design ensemble `{(w_α, v_α)}` on `S(ℂ^q)`,
`𝔼_{v}[S_j(P_v)] = (2q / (q + 1)) * ((n + 1 - j) / (n + 1)) * S_j(P)` for all `0 ≤ j ≤ n`. -/
theorem opShadow_haar_single_site_eq {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op (n + 1) q}
    (hP : IsQMDSCode (n + 1) q d B P)
    (i : Fin (n + 1)) (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → Fin q → ℂ) (hHaar : IsHaar2Design w v)
    (j : ℕ) (hj : j ≤ n) :
    ∑ α : ι, w α * opShadow (qmdsK (n + 1) q d) (oneSiteProj i e (v α) P) j =
      ((2 * (q : ℝ)) / ((q : ℝ) + 1)) * (((n + 1 - j : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        opShadow (qmdsK (n + 1) q d) P j := by
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  have hq0C : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hq1C : ((q : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    exact_mod_cast ne_of_gt this
  -- First prove the subset-level identity for any T ⊆ Fin n:
  -- ∑ α, w α * opShadowT K (P_{v_α}) T = (2q/(q+1)) * opShadowT K P (T.image e)!
  have hsub : ∀ T : Finset (Fin n),
      ∑ α : ι, w α * opShadowT (qmdsK (n + 1) q d) (oneSiteProj i e (v α) P) T =
      ((2 * (q : ℝ)) / ((q : ℝ) + 1)) *
        opShadowT (qmdsK (n + 1) q d) P (T.image fun k => (e k).1) := by
    intro T
    let T' : Finset (Fin (n + 1)) := T.image fun k => (e k).1
    have hi_not_T' : i ∉ T' := by
      intro h; rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
      have hne := (Finset.mem_compl.mp (e k).2)
      exact hne (Finset.mem_singleton.mpr hk)
    -- Prove the complex trace identity before taking Re and scaling by K⁻²!
    have htrC : ∑ α : ι, (w α : ℂ) * (opTensor2 (oneSiteProj i e (v α) P) * rainsProj n q T).trace =
        ((2 * (q : ℂ)) / ((q : ℂ) + 1)) * (opTensor2 P * rainsProj (n + 1) q T').trace := by
      -- Reindex QConfig (n+1) q ≃ Fin q × QConfig n q via site i and e
      let eCfg : (Fin q × QConfig n q) ≃ QConfig (n + 1) q :=
        { toFun := fun p => glueConfig {i} (fun _ => p.1) (fun k => p.2 (e.symm k))
          invFun := fun x => (x i, fun k => x (e k).1)
          left_inv := fun ⟨a, x⟩ => Prod.ext (by simp [glueConfig])
            (funext fun k => by
              have hne : (e k).1 ≠ i := by
                have := Finset.mem_compl.mp (e k).2; simpa using this
              simp [glueConfig, hne])
          right_inv := fun x => funext fun k => by
            by_cases hk : k = i
            · subst hk; simp [glueConfig]
            · have hk' : k ∈ ({i} : Finset (Fin (n + 1)))ᶜ := by simp [hk]
              simp [glueConfig, hk, show (e (e.symm ⟨k, hk'⟩)).1 = k by simp] }
      let eCfg2 : ((Fin q × QConfig n q) × (Fin q × QConfig n q)) ≃
          (QConfig (n + 1) q × QConfig (n + 1) q) := Equiv.prodCongr eCfg eCfg
      -- Factor rainsProj (n+1) q T' across site i (which is ∉ T', so Π⁺_i) and Fin n!
      have hrains_fac : ∀ (a₁ a₂ b₁ b₂ : Fin q) (x₁ x₂ y₁ y₂ : QConfig n q),
          rainsProj (n + 1) q T' (eCfg (a₁, x₁), eCfg (a₂, x₂)) (eCfg (b₁, y₁), eCfg (b₂, y₂)) =
          siteSymmProj q 1 (a₁, a₂) (b₁, b₂) * rainsProj n q T (x₁, x₂) (y₁, y₂) := by
        intro a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂
        simp only [rainsProj, Matrix.of_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [hi_not_T', eCfg, glueConfig]
        · refine (Finset.prod_bij (fun (k : Fin n) _ => (e k).1) ?_ ?_ ?_ ?_).symm
          · intro k _
            have hne : (e k).1 ≠ i := by have := Finset.mem_compl.mp (e k).2; simpa using this
            exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          · intro k₁ _ k₂ _ heq; exact e.injective (Subtype.ext heq)
          · intro m hm
            have hm' : m ∈ ({i} : Finset (Fin (n + 1)))ᶜ := by
              simp [(Finset.mem_erase.mp hm).1]
            exact ⟨e.symm ⟨m, hm'⟩, Finset.mem_univ _, by simp⟩
          · intro k _
            have hne : (e k).1 ≠ i := by have := Finset.mem_compl.mp (e k).2; simpa using this
            have hmem : (e k).1 ∈ T' ↔ k ∈ T := by
              simp only [T', Finset.mem_image]
              exact ⟨fun ⟨k', hk', heq⟩ => (e.injective (Subtype.ext heq)) ▸ hk', fun hk => ⟨k, hk, rfl⟩⟩
            have h1 : eCfg (a₁, x₁) (e k).1 = x₁ k := by simp [eCfg, glueConfig, hne]
            have h2 : eCfg (a₂, x₂) (e k).1 = x₂ k := by simp [eCfg, glueConfig, hne]
            have h3 : eCfg (b₁, y₁) (e k).1 = y₁ k := by simp [eCfg, glueConfig, hne]
            have h4 : eCfg (b₂, y₂) (e k).1 = y₂ k := by simp [eCfg, glueConfig, hne]
            simp only [hmem, h1, h2, h3, h4]
      -- Expand LHS trace and apply hHaar!
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, opTensor2, oneSiteProj,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      -- Rewrite RHS using eCfg2
      conv_rhs =>
        rw [← Equiv.sum_comp eCfg2]
        arg 2; arg 2; ext p
        rw [← Equiv.sum_comp eCfg2]
      -- Rearrange both sides to sum over x₁, x₂, y₁, y₂, a₁, a₂, b₁, b₂
      have hLHS_rw : ∑ α : ι, (w α : ℂ) *
          ∑ x : QConfig n q × QConfig n q, ∑ y : QConfig n q × QConfig n q,
            ((q : ℂ) * ∑ a₁ : Fin q, ∑ b₁ : Fin q, star (v α a₁) * v α b₁ * P (eCfg (a₁, x.1)) (eCfg (b₁, y.1))) *
            ((q : ℂ) * ∑ a₂ : Fin q, ∑ b₂ : Fin q, star (v α a₂) * v α b₂ * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2))) *
            rainsProj n q T y x =
          ((q : ℂ) * (q : ℂ)) *
          ∑ x : QConfig n q × QConfig n q, ∑ y : QConfig n q × QConfig n q,
            ∑ a₁ : Fin q, ∑ a₂ : Fin q, ∑ b₁ : Fin q, ∑ b₂ : Fin q,
              (∑ α : ι, (w α : ℂ) * (v α b₁ * star (v α a₁) * (v α b₂ * star (v α a₂)))) *
              (P (eCfg (a₁, x.1)) (eCfg (b₁, y.1)) * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2)) * rainsProj n q T y x) := by
        rw [Finset.mul_sum]
        -- Pull ∑ α inside all sums
        trans ∑ x : QConfig n q × QConfig n q, ∑ y : QConfig n q × QConfig n q,
            ∑ α : ι, (w α : ℂ) *
              (((q : ℂ) * ∑ a₁ : Fin q, ∑ b₁ : Fin q, star (v α a₁) * v α b₁ * P (eCfg (a₁, x.1)) (eCfg (b₁, y.1))) *
               ((q : ℂ) * ∑ a₂ : Fin q, ∑ b₂ : Fin q, star (v α a₂) * v α b₂ * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2))) *
               rainsProj n q T y x)
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          -- Expand product of sums over (a₁, b₁) and (a₂, b₂)
          have hstep : ∀ α : ι,
              (w α : ℂ) *
                (((q : ℂ) * ∑ a₁ : Fin q, ∑ b₁ : Fin q, star (v α a₁) * v α b₁ * P (eCfg (a₁, x.1)) (eCfg (b₁, y.1))) *
                 ((q : ℂ) * ∑ a₂ : Fin q, ∑ b₂ : Fin q, star (v α a₂) * v α b₂ * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2))) *
                 rainsProj n q T y x) =
              ((q : ℂ) * (q : ℂ)) *
                ∑ a₁ : Fin q, ∑ a₂ : Fin q, ∑ b₁ : Fin q, ∑ b₂ : Fin q,
                  (w α : ℂ) * (v α b₁ * star (v α a₁) * (v α b₂ * star (v α a₂))) *
                  (P (eCfg (a₁, x.1)) (eCfg (b₁, y.1)) * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2)) * rainsProj n q T y x) := by
            intro α
            have h1 : (∑ a₁ : Fin q, ∑ b₁ : Fin q, star (v α a₁) * v α b₁ * P (eCfg (a₁, x.1)) (eCfg (b₁, y.1))) *
                (∑ a₂ : Fin q, ∑ b₂ : Fin q, star (v α a₂) * v α b₂ * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2))) =
                ∑ a₁ : Fin q, ∑ a₂ : Fin q, ∑ b₁ : Fin q, ∑ b₂ : Fin q,
                  (star (v α a₁) * v α b₁ * P (eCfg (a₁, x.1)) (eCfg (b₁, y.1))) *
                  (star (v α a₂) * v α b₂ * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_mul]
              trans ∑ b₁ : Fin q, ∑ a₂ : Fin q, ∑ b₂ : Fin q,
                  (star (v α a₁) * v α b₁ * P (eCfg (a₁, x.1)) (eCfg (b₁, y.1))) *
                  (star (v α a₂) * v α b₂ * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2)))
              · refine Finset.sum_congr rfl fun b₁ _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.mul_sum]
              · exact Finset.sum_comm
            calc (w α : ℂ) *
                  (((q : ℂ) * ∑ a₁ : Fin q, ∑ b₁ : Fin q, star (v α a₁) * v α b₁ * P (eCfg (a₁, x.1)) (eCfg (b₁, y.1))) *
                   ((q : ℂ) * ∑ a₂ : Fin q, ∑ b₂ : Fin q, star (v α a₂) * v α b₂ * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2))) *
                   rainsProj n q T y x)
                = ((q : ℂ) * (q : ℂ)) * ((w α : ℂ) * rainsProj n q T y x *
                    ((∑ a₁ : Fin q, ∑ b₁ : Fin q, star (v α a₁) * v α b₁ * P (eCfg (a₁, x.1)) (eCfg (b₁, y.1))) *
                     (∑ a₂ : Fin q, ∑ b₂ : Fin q, star (v α a₂) * v α b₂ * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2))))) := by ring
              _ = _ := by
                rw [h1]; congr 1
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₁ _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
          simp_rw [hstep, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => by rw [Finset.sum_mul]
      change ∑ α : ι, (w α : ℂ) *
          ∑ x : QConfig n q × QConfig n q, ∑ y : QConfig n q × QConfig n q,
            ((q : ℂ) * ∑ a₁ : Fin q, ∑ b₁ : Fin q, star (v α a₁) * v α b₁ * P (eCfg (a₁, x.1)) (eCfg (b₁, y.1))) *
            ((q : ℂ) * ∑ a₂ : Fin q, ∑ b₂ : Fin q, star (v α a₂) * v α b₂ * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2))) *
            rainsProj n q T y x = _
      rw [hLHS_rw]
      have hsub_haar : ∑ x : QConfig n q × QConfig n q, ∑ y : QConfig n q × QConfig n q,
          ∑ a₁ : Fin q, ∑ a₂ : Fin q, ∑ b₁ : Fin q, ∑ b₂ : Fin q,
            (∑ α : ι, (w α : ℂ) * (v α b₁ * star (v α a₁) * (v α b₂ * star (v α a₂)))) *
            (P (eCfg (a₁, x.1)) (eCfg (b₁, y.1)) * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2)) * rainsProj n q T y x) =
          ((2 : ℂ) / ((q : ℂ) * ((q : ℂ) + 1))) *
          ∑ x : QConfig n q × QConfig n q, ∑ y : QConfig n q × QConfig n q,
            ∑ a₁ : Fin q, ∑ a₂ : Fin q, ∑ b₁ : Fin q, ∑ b₂ : Fin q,
              siteSymmProj q 1 (b₁, b₂) (a₁, a₂) *
              (P (eCfg (a₁, x.1)) (eCfg (b₁, y.1)) * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2)) * rainsProj n q T y x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [hHaar b₁ b₂ a₁ a₂, mul_assoc]
      rw [hsub_haar]
      have hcoeff : (q : ℂ) * (q : ℂ) * (2 / ((q : ℂ) * ((q : ℂ) + 1))) = 2 * (q : ℂ) / ((q : ℂ) + 1) := by
        field_simp [hq0C, hq1C]
      rw [← mul_assoc, hcoeff]
      refine congr_arg (((2 * (q : ℂ)) / ((q : ℂ) + 1)) * ·) ?_
      -- Match the remaining sum with RHS using hrains_fac!
      -- Collapse into 4 sums over (x, y, a, b) and swap (y, a) via Finset.sum_comm!
      have hL4 : ∑ x : QConfig n q × QConfig n q, ∑ y : QConfig n q × QConfig n q,
          ∑ a₁ : Fin q, ∑ a₂ : Fin q, ∑ b₁ : Fin q, ∑ b₂ : Fin q,
            siteSymmProj q 1 (b₁, b₂) (a₁, a₂) *
            (P (eCfg (a₁, x.1)) (eCfg (b₁, y.1)) * P (eCfg (a₂, x.2)) (eCfg (b₂, y.2)) * rainsProj n q T y x) =
          ∑ x : QConfig n q × QConfig n q, ∑ a : Fin q × Fin q,
            ∑ y : QConfig n q × QConfig n q, ∑ b : Fin q × Fin q,
              P (eCfg (a.1, x.1)) (eCfg (b.1, y.1)) * P (eCfg (a.2, x.2)) (eCfg (b.2, y.2)) *
              rainsProj (n + 1) q T' (eCfg (b.1, y.1), eCfg (b.2, y.2)) (eCfg (a.1, x.1), eCfg (a.2, x.2)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        trans ∑ y : QConfig n q × QConfig n q, ∑ a : Fin q × Fin q, ∑ b : Fin q × Fin q,
            P (eCfg (a.1, x.1)) (eCfg (b.1, y.1)) * P (eCfg (a.2, x.2)) (eCfg (b.2, y.2)) *
            rainsProj (n + 1) q T' (eCfg (b.1, y.1), eCfg (b.2, y.2)) (eCfg (a.1, x.1), eCfg (a.2, x.2))
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [hrains_fac]; ring
        · exact Finset.sum_comm
      rw [hL4]
      let eSwap : ((QConfig n q × QConfig n q) × (Fin q × Fin q)) ≃
          ((Fin q × QConfig n q) × (Fin q × QConfig n q)) :=
        { toFun := fun p => ((p.2.1, p.1.1), (p.2.2, p.1.2))
          invFun := fun p => ((p.1.2, p.2.2), (p.1.1, p.2.1))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hOuter : ∑ x : QConfig n q × QConfig n q, ∑ a : Fin q × Fin q,
            ∑ y : QConfig n q × QConfig n q, ∑ b : Fin q × Fin q,
              P (eCfg (a.1, x.1)) (eCfg (b.1, y.1)) * P (eCfg (a.2, x.2)) (eCfg (b.2, y.2)) *
              rainsProj (n + 1) q T' (eCfg (b.1, y.1), eCfg (b.2, y.2)) (eCfg (a.1, x.1), eCfg (a.2, x.2)) =
          ∑ p : (QConfig n q × QConfig n q) × (Fin q × Fin q),
            ∑ q' : (QConfig n q × QConfig n q) × (Fin q × Fin q),
              P (eCfg2 (eSwap p)).1 (eCfg2 (eSwap q')).1 * P (eCfg2 (eSwap p)).2 (eCfg2 (eSwap q')).2 *
              rainsProj (n + 1) q T' (eCfg2 (eSwap q')) (eCfg2 (eSwap p)) := by
        symm
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]; rfl
      rw [hOuter]
      trans ∑ p : (Fin q × QConfig n q) × (Fin q × QConfig n q),
          ∑ q' : (QConfig n q × QConfig n q) × (Fin q × Fin q),
            P (eCfg2 p).1 (eCfg2 (eSwap q')).1 * P (eCfg2 p).2 (eCfg2 (eSwap q')).2 *
            rainsProj (n + 1) q T' (eCfg2 (eSwap q')) (eCfg2 p)
      · exact Equiv.sum_comp eSwap (fun p => ∑ q' : (QConfig n q × QConfig n q) × (Fin q × Fin q),
          P (eCfg2 p).1 (eCfg2 (eSwap q')).1 * P (eCfg2 p).2 (eCfg2 (eSwap q')).2 *
          rainsProj (n + 1) q T' (eCfg2 (eSwap q')) (eCfg2 p))
      · refine Finset.sum_congr rfl fun p _ => ?_
        exact Equiv.sum_comp eSwap (fun q' =>
          P (eCfg2 p).1 (eCfg2 q').1 * P (eCfg2 p).2 (eCfg2 q').2 *
          rainsProj (n + 1) q T' (eCfg2 q') (eCfg2 p))
    -- Take real parts of htrC and multiply by K⁻²!
    have hre := congr_arg Complex.re htrC
    simp only [complex_re_sum] at hre
    have hLHS_re : ∑ α : ι, ((w α : ℂ) * (opTensor2 (oneSiteProj i e (v α) P) * rainsProj n q T).trace).re =
        ∑ α : ι, w α * ((opTensor2 (oneSiteProj i e (v α) P) * rainsProj n q T).trace).re :=
      Finset.sum_congr rfl fun α _ => by simp [Complex.mul_re]
    have hRHS_re : (((2 * (q : ℂ)) / ((q : ℂ) + 1)) * (opTensor2 P * rainsProj (n + 1) q T').trace).re =
        ((2 * (q : ℝ)) / ((q : ℝ) + 1)) * ((opTensor2 P * rainsProj (n + 1) q T').trace).re := by
      have hc : (2 * (q : ℂ)) / ((q : ℂ) + 1) = (((2 * (q : ℝ)) / ((q : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hLHS_re, hRHS_re] at hre
    simp only [opShadowT]
    have h1 : ∑ α : ι, w α * (((qmdsK (n + 1) q d : ℝ) ^ 2)⁻¹ *
          ((opTensor2 (oneSiteProj i e (v α) P) * rainsProj n q T).trace).re) =
        ((qmdsK (n + 1) q d : ℝ) ^ 2)⁻¹ *
          ∑ α : ι, w α * ((opTensor2 (oneSiteProj i e (v α) P) * rainsProj n q T).trace).re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
    rw [h1, hre]; ring
  -- Sum hsub over all T ∈ (Finset.univ : Finset (Fin n)).powersetCard j!
  simp only [opShadow]
  trans ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      ∑ α : ι, w α * opShadowT (qmdsK (n + 1) q d) (oneSiteProj i e (v α) P) T
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
  · rw [Finset.sum_congr rfl fun T _ => hsub T, ← Finset.mul_sum]
    -- Every T with |T| = j has |T.image e| = j, so opShadowT K P (T.image e) = formalShadowT (n+1) mC q (T.image e) is constant!
    obtain ⟨T0, _, hT0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (n + 1)))) (n := j)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hsum_L : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          opShadowT (qmdsK (n + 1) q d) P (T.image fun k => (e k).1) =
        (n.choose j : ℝ) * formalShadowT (n + 1) (qmdsMc (n + 1) d) q T0 := by
      trans ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          formalShadowT (n + 1) (qmdsMc (n + 1) d) q T0
      · refine Finset.sum_congr rfl fun T hT => ?_
        rw [opShadowT_qmds_eq_formalShadowT hP]
        apply formalShadowT_eq_of_card_eq
        rw [Finset.card_image_of_injective T (fun a b hab => e.injective (Subtype.ext hab)),
            (Finset.mem_powersetCard.mp hT).2, hT0]
      · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_R : ∑ T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard j,
          opShadowT (qmdsK (n + 1) q d) P T =
        ((n + 1).choose j : ℝ) * formalShadowT (n + 1) (qmdsMc (n + 1) d) q T0 := by
      trans ∑ _T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard j,
          formalShadowT (n + 1) (qmdsMc (n + 1) d) q T0
      · refine Finset.sum_congr rfl fun T hT => ?_
        rw [opShadowT_qmds_eq_formalShadowT hP]
        exact formalShadowT_eq_of_card_eq ((Finset.mem_powersetCard.mp hT).2.trans hT0.symm)
      · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_L, hsum_R]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hbin : ((n + 1 - j : ℕ) : ℝ) * ((n + 1).choose j : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
      have hnat : (n + 1 - j) * (n + 1).choose j = (n + 1) * n.choose j := by
        have h1 := Nat.choose_succ_right_eq (n + 1) j
        have h2 := Nat.add_one_mul_choose_eq n j
        linarith
      exact_mod_cast hnat
    have hfrac : (((n + 1 - j : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((n + 1).choose j : ℝ) = (n.choose j : ℝ) := by
      rw [div_mul_eq_mul_div, hbin, mul_div_cancel_left₀ _ hn1]
    calc (2 * (q : ℝ) / ((q : ℝ) + 1)) * ((n.choose j : ℝ) * formalShadowT (n + 1) (qmdsMc (n + 1) d) q T0)
        = (2 * (q : ℝ) / ((q : ℝ) + 1)) *
            ((((n + 1 - j : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((n + 1).choose j : ℝ) *
              formalShadowT (n + 1) (qmdsMc (n + 1) d) q T0) := by rw [hfrac]
      _ = _ := by ring

end OperatorShadow

/-! ### Part 3: Theorem 2(a) — AME Identity Eq. (13), `q ≥ 6` All-QMDS Positivity, and `q ≤ 5` Negativity -/

/-- Exact bridge between our `formalShadowT (2*r) r q T` and `AmeStatesInvariantBarriers.rainsShadow (2*r) q T`. -/
lemma formalShadowT_ame_eq_rainsShadow (r q : ℕ) (hq : 1 ≤ q) (T : Finset (Fin (2 * r))) :
    formalShadowT (2 * r) r q T =
      (2 : ℝ)⁻¹ ^ (2 * r) * InfoTheory.PaperProofs.AmeStatesInvariantBarriers.rainsShadow (2 * r) q T := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  simp only [formalShadowT, InfoTheory.PaperProofs.AmeStatesInvariantBarriers.rainsShadow]
  rw [mul_inv, ← inv_pow, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  have hSle : S.card ≤ 2 * r := by simpa using Finset.card_le_univ S
  have hpow : ((q : ℝ) ^ r)⁻¹ * (q : ℝ) ^ Int.natAbs ((S.card : ℤ) - (r : ℤ)) =
      ((q : ℝ) ^ min S.card (2 * r - S.card))⁻¹ := by
    by_cases h : S.card ≤ r
    · have hmin : min S.card (2 * r - S.card) = S.card := Nat.min_eq_left (by omega)
      have habs : Int.natAbs ((S.card : ℤ) - (r : ℤ)) = r - S.card := by omega
      rw [hmin, habs]
      have h1 : (q : ℝ) ^ r = (q : ℝ) ^ (r - S.card) * (q : ℝ) ^ S.card := by
        rw [← pow_add, show r - S.card + S.card = r by omega]
      rw [h1]; field_simp [pow_ne_zero _ hq0]
    · have hmin : min S.card (2 * r - S.card) = 2 * r - S.card := Nat.min_eq_right (by omega)
      have habs : Int.natAbs ((S.card : ℤ) - (r : ℤ)) = S.card - r := by omega
      rw [hmin, habs]
      have hs : S.card - r + (2 * r - S.card) = r := by omega
      have h1 : (q : ℝ) ^ r = (q : ℝ) ^ (S.card - r) * (q : ℝ) ^ (2 * r - S.card) := by
        rw [← pow_add, hs]
      rw [h1]; field_simp [pow_ne_zero _ hq0]
  calc ((q : ℝ) ^ r)⁻¹ * ((-1 : ℝ) ^ (S ∩ T).card * (q : ℝ) ^ Int.natAbs ((S.card : ℤ) - (r : ℤ)))
      = (-1 : ℝ) ^ (S ∩ T).card * (((q : ℝ) ^ r)⁻¹ * (q : ℝ) ^ Int.natAbs ((S.card : ℤ) - (r : ℤ))) := by ring
    _ = (-1 : ℝ) ^ (S ∩ T).card * ((q : ℝ) ^ min S.card (2 * r - S.card))⁻¹ := by rw [hpow]

/-- The central alternating sum `B_r(q)` in Eq. (13). -/
noncomputable def ameBr (r q : ℕ) : ℝ :=
  ((2 * r).choose r : ℝ) -
    2 * ∑ u ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (u - 1) * ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ u)⁻¹

/-- **Theorem 2(a) (Eq. (13))**: For all `q ≥ 2` and `r ≥ 1`,
`2^{2r} q^r S_{2r}(2r, r, q) = 2 ((q - 1)^2 / q)^r + (-1)^{r + 1} B_r(q)`. -/
theorem ame_shadow_eq13 (r q : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    (2 : ℝ) ^ (2 * r) * (q : ℝ) ^ r * formalShadow (2 * r) r q (2 * r) =
      2 * ((((q : ℝ) - 1) ^ 2 / (q : ℝ)) ^ r) + (-1 : ℝ) ^ (r + 1) * ameBr r q := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  -- Note formalShadow (2*r) r q (2*r) = formalShadowT (2*r) r q Finset.univ
  have hTuniv : formalShadow (2 * r) r q (2 * r) = formalShadowT (2 * r) r q Finset.univ := by
    simp only [formalShadow]
    have hfilt : (Finset.univ : Finset (Fin (2 * r))).powersetCard (2 * r) = {Finset.univ} := by
      ext T; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_univ_of_card T (by simpa using h), fun h => by rw [h]; simp⟩
    rw [hfilt, Finset.sum_singleton]
  rw [hTuniv, formalShadowT_ame_eq_rainsShadow r q (by omega)]
  have h2r_even : Even (Finset.univ : Finset (Fin (2 * r))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact ⟨r, by omega⟩
  have hame := InfoTheory.PaperProofs.AmeStatesInvariantBarriers.rainsShadow_even_eq
    (2 * r) q Finset.univ h2r_even
  rw [hame]
  have hcard : (Finset.univ : Finset (Fin (2 * r))).card = 2 * r := by simp
  rw [hcard, Nat.sub_self, pow_zero, mul_one]
  -- Simplify (2^{2r} q^r) * (2^{-2r}) = q^r
  have hcancel : (2 : ℝ) ^ (2 * r) * (q : ℝ) ^ r * (2 : ℝ)⁻¹ ^ (2 * r) = (q : ℝ) ^ r := by
    rw [inv_pow]; field_simp
  rw [← mul_assoc, hcancel]
  -- First term: q^r * 2 * (1 - 1/q)^{2r} = 2 * ((q - 1)^2 / q)^r
  have hterm1 : (q : ℝ) ^ r * (2 * (1 - 1 / (q : ℝ)) ^ (2 * r)) =
      2 * ((((q : ℝ) - 1) ^ 2 / (q : ℝ)) ^ r) := by
    have h1 : (1 - 1 / (q : ℝ)) ^ (2 * r) = ((((q : ℝ) - 1) ^ 2) / (q : ℝ) ^ 2) ^ r := by
      rw [pow_mul]
      congr 1; field_simp [hq0]
    rw [h1, div_pow, div_pow, ← pow_mul, mul_comm 2 r, pow_mul]
    field_simp [pow_ne_zero r hq0]; ring
  -- Second term: - q^r * ∑_S (-1)^{|S|} q^{-max(|S|, 2r-|S|)} = (-1)^{r+1} B_r(q)!
  have hterm2 : -(q : ℝ) ^ r * ∑ S : Finset (Fin (2 * r)),
      (-1 : ℝ) ^ (S ∩ Finset.univ).card * ((q : ℝ) ^ max S.card (2 * r - S.card))⁻¹ =
      (-1 : ℝ) ^ (r + 1) * ameBr r q := by
    -- Group by s = S.card ∈ range (2*r + 1)
    have hgroup : ∑ S : Finset (Fin (2 * r)),
        (-1 : ℝ) ^ (S ∩ Finset.univ).card * ((q : ℝ) ^ max S.card (2 * r - S.card))⁻¹ =
        ∑ s ∈ Finset.range (2 * r + 1),
          (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * ((q : ℝ) ^ max s (2 * r - s))⁻¹ := by
      simp_rw [Finset.inter_univ]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin (2 * r)) => S.card)
        (t := Finset.range (2 * r + 1)) (fun S _ => by
          rw [Finset.mem_range]
          have hle : S.card ≤ 2 * r := by simpa using Finset.card_le_univ S
          omega)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hfilt : (Finset.univ : Finset (Finset (Fin (2 * r)))).filter (fun S => S.card = s) =
          (Finset.univ : Finset (Fin (2 * r))).powersetCard s := by ext S; simp [Finset.mem_powersetCard]
      rw [hfilt]
      trans ∑ _S ∈ (Finset.univ : Finset (Fin (2 * r))).powersetCard s,
          (-1 : ℝ) ^ s * ((q : ℝ) ^ max s (2 * r - s))⁻¹
      · exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hgroup]
    -- Split s ∈ range (2*r + 1) into s = r, s = r - u (u ∈ Icc 1 r), and s = r + u (u ∈ Icc 1 r)!
    have hsplit : ∑ s ∈ Finset.range (2 * r + 1),
        (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * ((q : ℝ) ^ max s (2 * r - s))⁻¹ =
        (-1 : ℝ) ^ r * ((2 * r).choose r : ℝ) * ((q : ℝ) ^ r)⁻¹ +
        2 * ∑ u ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ (r + u) * ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ (r + u))⁻¹ := by
      have h1 : ∑ s ∈ Finset.range (2 * r + 1),
          (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * ((q : ℝ) ^ max s (2 * r - s))⁻¹ =
          (∑ s ∈ Finset.range r, (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * ((q : ℝ) ^ max s (2 * r - s))⁻¹) +
          (-1 : ℝ) ^ r * ((2 * r).choose r : ℝ) * ((q : ℝ) ^ max r (2 * r - r))⁻¹ +
          (∑ s ∈ Finset.Ico (r + 1) (2 * r + 1),
            (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * ((q : ℝ) ^ max s (2 * r - s))⁻¹) := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ 2 * r + 1), Finset.sum_range_succ]
      rw [h1, show max r (2 * r - r) = r by omega]
      -- Show both tail sums equal ∑ u ∈ Icc 1 r, (-1)^(r+u) C(2r, r+u) q^{-(r+u)}!
      have hhi : ∑ s ∈ Finset.Ico (r + 1) (2 * r + 1),
          (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * ((q : ℝ) ^ max s (2 * r - s))⁻¹ =
          ∑ u ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (r + u) * ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ (r + u))⁻¹ := by
        refine Finset.sum_bij (fun s _ => s - r) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_Icc]; omega
        · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ico] at hs₁ hs₂; omega
        · intro u hu; rw [Finset.mem_Icc] at hu
          exact ⟨r + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s hs; rw [Finset.mem_Ico] at hs
          rw [show r + (s - r) = s by omega, show max s (2 * r - s) = s by omega]
      have hlo : ∑ s ∈ Finset.range r,
          (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * ((q : ℝ) ^ max s (2 * r - s))⁻¹ =
          ∑ u ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (r + u) * ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ (r + u))⁻¹ := by
        refine Finset.sum_bij (fun s _ => r - s) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
        · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_range] at hs₁ hs₂; omega
        · intro u hu; rw [Finset.mem_Icc] at hu
          exact ⟨r - u, Finset.mem_range.mpr (by omega), by omega⟩
        · intro s hs; rw [Finset.mem_range] at hs
          have hsym : (2 * r).choose (r + (r - s)) = (2 * r).choose s := by
            rw [← Nat.choose_symm (by omega : r + (r - s) ≤ 2 * r)]; congr 1; omega
          have hmax : max s (2 * r - s) = r + (r - s) := by omega
          have hsign : (-1 : ℝ) ^ (r + (r - s)) = (-1 : ℝ) ^ s := by
            have hev : (r + (r - s)) = s + 2 * (r - s) := by omega
            rw [hev, pow_add, pow_mul]; norm_num
          rw [hsym, hmax, hsign]
      rw [hhi, hlo]; ring
    rw [hsplit]
    have h1' : -(q : ℝ) ^ r * ((-1 : ℝ) ^ r * ((2 * r).choose r : ℝ) * ((q : ℝ) ^ r)⁻¹) =
        (-1 : ℝ) ^ (r + 1) * ((2 * r).choose r : ℝ) := by
      rw [pow_succ]; field_simp [pow_ne_zero r hq0]
    have h2' : -(q : ℝ) ^ r * (2 * ∑ u ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (r + u) * ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ (r + u))⁻¹) =
        (-1 : ℝ) ^ (r + 1) * (-(2 * ∑ u ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ (u - 1) * ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ u)⁻¹)) := by
      rw [← mul_assoc, Finset.mul_sum, mul_neg, ← mul_assoc, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      have hpu : (q : ℝ) ^ (r + u) = (q : ℝ) ^ r * (q : ℝ) ^ u := pow_add _ _ _
      have hsign : (-1 : ℝ) ^ (r + u) = (-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (u - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpu, mul_inv, hsign]; field_simp [pow_ne_zero r hq0]
    rw [mul_add, h1', h2']
    simp only [ameBr]; ring
  calc (q : ℝ) ^ r * (2 * (1 - 1 / (q : ℝ)) ^ (2 * r) -
          ∑ S : Finset (Fin (2 * r)), (-1 : ℝ) ^ (S ∩ Finset.univ).card * ((q : ℝ) ^ max S.card (2 * r - S.card))⁻¹)
      = (q : ℝ) ^ r * (2 * (1 - 1 / (q : ℝ)) ^ (2 * r)) +
        (-(q : ℝ) ^ r * ∑ S : Finset (Fin (2 * r)),
          (-1 : ℝ) ^ (S ∩ Finset.univ).card * ((q : ℝ) ^ max S.card (2 * r - S.card))⁻¹) := by ring
    _ = 2 * ((((q : ℝ) - 1) ^ 2 / (q : ℝ)) ^ r) + (-1 : ℝ) ^ (r + 1) * ameBr r q := by
        rw [hterm1, hterm2]

/-- **Theorem 2(a) (`ame_Br_bounds`)**: For all `q ≥ 2` and `r ≥ 1`,
`(1 - 2 / q) * C(2r, r) < B_r(q) < C(2r, r)`. -/
theorem ame_Br_bounds (r q : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    (1 - 2 / (q : ℝ)) * ((2 * r).choose r : ℝ) < ameBr r q ∧
    ameBr r q < ((2 * r).choose r : ℝ) := by
  -- Define a_u := C(2r, r + u) * q^{-u} for 1 ≤ u ≤ r; show strictly decreasing positive terms!
  let a : ℕ → ℝ := fun u => ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ u)⁻¹
  have hq0 : (0 : ℝ) < q := by positivity
  have ha_pos : ∀ u, 1 ≤ u → u ≤ r → 0 < a u := fun u h1 h2 => by
    dsimp [a]; apply mul_pos
    · exact_mod_cast Nat.choose_pos (by omega : r + u ≤ 2 * r)
    · positivity
  have ha_dec : ∀ u, 1 ≤ u → u < r → a (u + 1) < a u := by
    intro u h1 h2
    dsimp [a]
    -- C(2r, r + u + 1) < C(2r, r + u) and q^{-(u+1)} < q^{-u}
    have hch : ((2 * r).choose (r + (u + 1)) : ℝ) < ((2 * r).choose (r + u) : ℝ) := by
      have hnat : (2 * r).choose (r + (u + 1)) * (r + u + 1) = (2 * r).choose (r + u) * (r - u) := by
        have := Nat.choose_succ_right_eq (2 * r) (r + u)
        rw [show 2 * r - (r + u) = r - u by omega, show r + u + 1 = r + (u + 1) by omega] at this
        linarith
      have hpos : 0 < (2 * r).choose (r + u) := Nat.choose_pos (by omega)
      have hlt : r - u < r + u + 1 := by omega
      exact_mod_cast (by nlinarith : (2 * r).choose (r + (u + 1)) < (2 * r).choose (r + u))
    have hpow : ((q : ℝ) ^ (u + 1))⁻¹ < ((q : ℝ) ^ u)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity), pow_succ]
      have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
      nlinarith [pow_pos hq0 u]
    calc ((2 * r).choose (r + (u + 1)) : ℝ) * ((q : ℝ) ^ (u + 1))⁻¹
        < ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ (u + 1))⁻¹ :=
          mul_lt_mul_of_pos_right hch (by positivity)
      _ < ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ u)⁻¹ :=
          mul_lt_mul_of_pos_left hpow (by exact_mod_cast Nat.choose_pos (by omega : r + u ≤ 2 * r))
  -- Alternating series bracket: 0 < ∑_{u=1}^r (-1)^{u-1} a_u ≤ a_1 < C(2r, r) / q!
  have halt : ∀ m : ℕ, 1 ≤ m → m ≤ r →
      0 < ∑ u ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (u - 1) * a u ∧
      ∑ u ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (u - 1) * a u ≤ a 1 := by
    -- Stronger induction: pair consecutive terms (2k-1, 2k)!
    intro m hm1 hmr
    -- Prove by 2-step induction on m
    have haux : ∀ k : ℕ,
        (2 * k + 1 ≤ r →
          0 < ∑ u ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ (u - 1) * a u ∧
          ∑ u ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ (u - 1) * a u ≤ a 1) ∧
        (1 ≤ k → 2 * k ≤ r →
          0 < ∑ u ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (u - 1) * a u ∧
          ∑ u ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (u - 1) * a u ≤ a 1) := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun h1 => ?_, fun h => by omega⟩
        simp only [Nat.mul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
          pow_zero, one_mul]
        exact ⟨ha_pos 1 le_rfl h1, le_rfl⟩
      | succ k ih =>
        have h2k2 : 2 * (k + 1) ≤ r →
            0 < ∑ u ∈ Finset.Icc 1 (2 * (k + 1)), (-1 : ℝ) ^ (u - 1) * a u ∧
            ∑ u ∈ Finset.Icc 1 (2 * (k + 1)), (-1 : ℝ) ^ (u - 1) * a u ≤ a 1 := by
          intro hle
          have hpair : ∑ u ∈ Finset.Icc 1 (2 * (k + 1)), (-1 : ℝ) ^ (u - 1) * a u =
              (if k = 0 then 0 else ∑ u ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (u - 1) * a u) +
              (a (2 * k + 1) - a (2 * k + 2)) := by
            by_cases hk0 : k = 0
            · subst hk0
              have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
              rw [hIcc, Finset.sum_pair (by decide)]; norm_num; ring
            · rw [if_neg hk0]
              have h1 : Finset.Icc 1 (2 * (k + 1)) = insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
              have hs1 : (-1 : ℝ) ^ (2 * k + 1 - 1) = 1 := by
                rw [show 2 * k + 1 - 1 = 2 * k by omega, pow_mul]; norm_num
              have hs2 : (-1 : ℝ) ^ (2 * k + 2 - 1) = -1 := by
                rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
              rw [hs1, hs2]; ring
          have hdiff : 0 < a (2 * k + 1) - a (2 * k + 2) := by
            linarith [ha_dec (2 * k + 1) (by omega) (by omega)]
          -- Upper bound: ∑_{1..2k+2} = ∑_{1..2k+1} - a(2k+2) < ∑_{1..2k+1} ≤ a 1!
          have hstep : ∑ u ∈ Finset.Icc 1 (2 * (k + 1)), (-1 : ℝ) ^ (u - 1) * a u =
              (∑ u ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ (u - 1) * a u) - a (2 * k + 2) := by
            have h1 : Finset.Icc 1 (2 * (k + 1)) = insert (2 * k + 2) (Finset.Icc 1 (2 * k + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [h1, Finset.sum_insert (by simp)]
            have hs2 : (-1 : ℝ) ^ (2 * k + 2 - 1) = -1 := by
              rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
            rw [hs2]; ring
          refine ⟨?_, ?_⟩
          · rw [hpair]
            by_cases hk0 : k = 0
            · rw [if_pos hk0, zero_add]; exact hdiff
            · rw [if_neg hk0]; linarith [(ih.2 (by omega) (by omega)).1]
          · rw [hstep]
            linarith [(ih.1 (by omega)).2, ha_pos (2 * k + 2) (by omega) hle]
        refine ⟨fun hle => ?_, fun _ hle => h2k2 hle⟩
        -- 2*(k+1) + 1: lower bound = ∑_{1..2k+2} + a(2k+3) > 0; upper bound = ∑_{1..2k+1} - (a(2k+2) - a(2k+3)) ≤ a 1!
        have hstep1 : ∑ u ∈ Finset.Icc 1 (2 * (k + 1) + 1), (-1 : ℝ) ^ (u - 1) * a u =
            (∑ u ∈ Finset.Icc 1 (2 * (k + 1)), (-1 : ℝ) ^ (u - 1) * a u) + a (2 * k + 3) := by
          have h1 : Finset.Icc 1 (2 * (k + 1) + 1) = insert (2 * k + 3) (Finset.Icc 1 (2 * (k + 1))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp; omega)]
          have hs3 : (-1 : ℝ) ^ (2 * k + 3 - 1) = 1 := by
            rw [show 2 * k + 3 - 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
          rw [hs3]; ring
        have hstep2 : ∑ u ∈ Finset.Icc 1 (2 * (k + 1) + 1), (-1 : ℝ) ^ (u - 1) * a u =
            (∑ u ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ (u - 1) * a u) - (a (2 * k + 2) - a (2 * k + 3)) := by
          have h1 : Finset.Icc 1 (2 * (k + 1) + 1) =
              insert (2 * k + 3) (insert (2 * k + 2) (Finset.Icc 1 (2 * k + 1))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have hs2 : (-1 : ℝ) ^ (2 * k + 2 - 1) = -1 := by
            rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
          have hs3 : (-1 : ℝ) ^ (2 * k + 3 - 1) = 1 := by
            rw [show 2 * k + 3 - 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
          rw [hs2, hs3]; ring
        refine ⟨?_, ?_⟩
        · rw [hstep1]; linarith [(h2k2 (by omega)).1, ha_pos (2 * k + 3) (by omega) hle]
        · rw [hstep2]; linarith [(ih.1 (by omega)).2, ha_dec (2 * k + 2) (by omega) (by omega)]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show m = 2 * k by omega] at hmr ⊢
      exact (haux k).2 (by omega) hmr
    · rw [hk] at hmr ⊢
      exact (haux k).1 hmr
  obtain ⟨hpos, hle⟩ := halt r hr le_rfl
  -- Strict inequality a 1 < C(2r, r) / q since C(2r, r + 1) < C(2r, r)!
  have ha1_lt : a 1 < ((2 * r).choose r : ℝ) / (q : ℝ) := by
    dsimp [a]
    rw [pow_one, div_eq_mul_inv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    have hnat : (2 * r).choose (r + 1) * (r + 1) = (2 * r).choose r * r := by
      have := Nat.choose_succ_right_eq (2 * r) r
      rw [show 2 * r - r = r by omega] at this; linarith
    have hpos_ch : 0 < (2 * r).choose r := Nat.choose_pos (by omega)
    exact_mod_cast (by nlinarith : (2 * r).choose (r + 1) < (2 * r).choose r)
  simp only [ameBr]
  have hsum_eq : ∑ u ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (u - 1) * ((2 * r).choose (r + u) : ℝ) * ((q : ℝ) ^ u)⁻¹ =
      ∑ u ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (u - 1) * a u :=
    Finset.sum_congr rfl fun u _ => by dsimp [a]; ring
  rw [hsum_eq]
  refine ⟨?_, ?_⟩
  · have : 2 * ∑ u ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (u - 1) * a u < 2 * (((2 * r).choose r : ℝ) / (q : ℝ)) := by
      linarith
    have heq : (1 - 2 / (q : ℝ)) * ((2 * r).choose r : ℝ) =
        ((2 * r).choose r : ℝ) - 2 * (((2 * r).choose r : ℝ) / (q : ℝ)) := by ring
    rw [heq]; linarith
  · linarith

/-- **Theorem 2(a) (`rains_shadow_ge_six_all_qmds`)**:
For EVERY integer `q ≥ 6`, every `d ≥ 2`, every `n ≥ 2d - 2`, and every `0 ≤ j ≤ n`,
the formal Rains shadow satisfies `S_j(n, n - d + 1, q) ≥ 0` (and strictly `> 0` whenever `n ≥ 2d - 1`).
Zero Rains shadow exclusions exist for all `q ≥ 6`! -/
theorem rains_shadow_ge_six_all_qmds (q d n j : ℕ) (hq : 6 ≤ q) (hd : 2 ≤ d)
    (hn : 2 * d - 2 ≤ n) (hj : j ≤ n) :
    0 ≤ formalShadow n (n - d + 1) q j ∧
    (2 * d - 1 ≤ n → 0 < formalShadow n (n - d + 1) q j) := by
  -- Set m = n - d + 1 ≥ 1, and k = 2*m - n = n - 2d + 2 ≥ 0!
  -- Start from the AME(2*m, q) shadow at length 2*m (which has S_j = 0 for odd j and S_j > 0 for even j),
  -- and shorten k times using formal_shadow_shortening_rec!
  set m := n - d + 1
  have hm : 1 ≤ m := by omega
  have hk_eq : 2 * m = n + (n + 2 - 2 * d) := by dsimp [m]; omega
  -- Base case at length 2*m: S_j(2*m, m, q) ≥ 0 for all j ≤ 2*m, and > 0 for all even j ≤ 2*m!
  have hbase : ∀ j' ≤ 2 * m, 0 ≤ formalShadow (2 * m) m q j' ∧
      (Even j' → 0 < formalShadow (2 * m) m q j') := by
    intro j' hj'
    obtain ⟨T0, _, hT0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (2 * m)))) (n := j') (by
      rw [Finset.card_univ, Fintype.card_fin]; exact hj')
    have hS : formalShadow (2 * m) m q j' = ((2 * m).choose j' : ℝ) * formalShadowT (2 * m) m q T0 := by
      simp only [formalShadow]
      trans ∑ _T ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard j', formalShadowT (2 * m) m q T0
      · exact Finset.sum_congr rfl fun T hT =>
          formalShadowT_eq_of_card_eq ((Finset.mem_powersetCard.mp hT).2.trans hT0.symm)
      · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hS, formalShadowT_ame_eq_rainsShadow m q (by omega)]
    have hch_pos : (0 : ℝ) < ((2 * m).choose j' : ℝ) := by exact_mod_cast Nat.choose_pos hj'
    rcases Nat.even_or_odd j' with hev | hodd
    · have hpos := InfoTheory.PaperProofs.AmeStatesInvariantBarriers.rainsShadow_lower_bound
        (2 * m) q (by omega) hq T0 (hT0.symm ▸ hev)
      have hgt : 0 < ((2 * m).choose j' : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * m) *
          InfoTheory.PaperProofs.AmeStatesInvariantBarriers.rainsShadow (2 * m) q T0) :=
        mul_pos hch_pos (mul_pos (by positivity) (lt_of_lt_of_le hpos.2 hpos.1))
      exact ⟨le_of_lt hgt, fun _ => hgt⟩
    · have hzero := InfoTheory.PaperProofs.AmeStatesInvariantBarriers.rainsShadow_odd_eq_zero
        (2 * m) q T0 (hT0.symm ▸ hodd)
      rw [hzero, mul_zero, mul_zero]
      exact ⟨le_rfl, fun hev => absurd hev (Nat.not_even_iff_odd.mpr hodd)⟩
  -- Inductive step: shortening k times from 2*m down to 2*m - k:
  -- For k = 0: ≥ 0 (and > 0 on even j). For k ≥ 1: STRICTLY > 0 on ALL j ≤ 2*m - k!
  have hind : ∀ k : ℕ, k ≤ m → ∀ j' ≤ 2 * m - k,
      0 ≤ formalShadow (2 * m - k) m q j' ∧ (1 ≤ k → 0 < formalShadow (2 * m - k) m q j') := by
    intro k
    induction k with
    | zero =>
      intro _ j' hj'
      exact ⟨(hbase j' (by omega)).1, fun h => by omega⟩
    | succ k ih =>
      intro hk j' hj'
      have hrec := formal_shadow_shortening_rec (2 * m - (k + 1)) m q j' hj'
      have hadd : 2 * m - (k + 1) + 1 = 2 * m - k := by omega
      rw [hadd] at hrec
      have hc1 : 0 < (((2 * m - k - j' : ℕ) : ℝ) / ((2 * m - k : ℕ) : ℝ)) := by
        apply div_pos <;> exact_mod_cast (by omega : 0 < _)
      have hc2 : 0 < (((j' + 1 : ℕ) : ℝ) / ((2 * m - k : ℕ) : ℝ)) := by
        apply div_pos <;> exact_mod_cast (by omega : 0 < _)
      have hnn1 := (ih (by omega) j' (by omega)).1
      have hnn2 := (ih (by omega) (j' + 1) (by omega)).1
      have hpos_all : 0 < formalShadow (2 * m - (k + 1)) m q j' := by
        rw [hrec]
        by_cases hk0 : k = 0
        · subst hk0
          rw [Nat.sub_zero] at hc1 hc2 hnn1 hnn2 ⊢
          -- At k = 0, one of j' and j' + 1 is even, so one of the two terms is strictly positive!
          rcases Nat.even_or_odd j' with hev | hodd
          · have hp1 := (hbase j' (by omega)).2 hev
            linarith [mul_pos hc1 hp1, mul_nonneg (le_of_lt hc2) hnn2]
          · have hev2 : Even (j' + 1) := hodd.add_one
            have hp2 := (hbase (j' + 1) (by omega)).2 hev2
            linarith [mul_nonneg (le_of_lt hc1) hnn1, mul_pos hc2 hp2]
        · have hp1 := (ih (by omega) j' (by omega)).2 (by omega)
          linarith [mul_pos hc1 hp1, mul_nonneg (le_of_lt hc2) hnn2]
      exact ⟨le_of_lt hpos_all, fun _ => hpos_all⟩
  have hres := hind (n + 2 - 2 * d) (by omega) j (by omega)
  have hlen : 2 * m - (n + 2 - 2 * d) = n := by omega
  rw [hlen] at hres
  exact ⟨hres.1, fun hgt => hres.2 (by omega)⟩

/-- **Theorem 2(a) (Converse — `q ∈ {2, 3, 4, 5}` negativity for large even `r`)**:
For every `q ∈ {2, 3, 4, 5}`, there exists `R₀` such that for every even `r ≥ R₀`,
`formalShadow (2 * r) r q (2 * r) < 0` (and for `q = 2`, every even `r ≥ 2` has `S_{2r} < 0`). -/
theorem rains_shadow_le_five_neg (q : ℕ) (hq : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) :
    (q = 2 → ∀ r : ℕ, 2 ≤ r → Even r → formalShadow (2 * r) r 2 (2 * r) < 0) ∧
    ∃ R₀ : ℕ, ∀ r : ℕ, R₀ ≤ r → Even r → formalShadow (2 * r) r q (2 * r) < 0 := by
  -- Key elementary bound: C(2r, r) ≥ 4^r / (2r + 1) for all r ≥ 0!
  have hcentral_lb : ∀ r : ℕ, (4 : ℝ) ^ r ≤ ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ) := by
    intro r
    have hsum : ∑ k ∈ Finset.range (2 * r + 1), (2 * r).choose k = 4 ^ r := by
      rw [Nat.sum_range_choose, show 2 ^ (2 * r) = 4 ^ r by rw [pow_mul]; norm_num]
    have hle : ∀ k ∈ Finset.range (2 * r + 1), (2 * r).choose k ≤ (2 * r).choose r := fun k _ => by
      simpa [Nat.mul_div_right r (by decide : 0 < 2)] using Nat.choose_le_middle k (2 * r)
    have hnat : 4 ^ r ≤ (2 * r + 1) * (2 * r).choose r := by
      calc 4 ^ r = ∑ k ∈ Finset.range (2 * r + 1), (2 * r).choose k := hsum.symm
        _ ≤ ∑ _k ∈ Finset.range (2 * r + 1), (2 * r).choose r := Finset.sum_le_sum hle
        _ = (2 * r + 1) * (2 * r).choose r := by simp
    exact_mod_cast hnat
  -- Suffices to show: for even r ≥ 1, if 2 * ((q-1)^2 / q)^r ≤ (1 - 2/q) * C(2r, r), then S_{2r} < 0!
  have hneg_of : ∀ (q' r : ℕ), 2 ≤ q' → 1 ≤ r → Even r →
      2 * ((((q' : ℝ) - 1) ^ 2 / (q' : ℝ)) ^ r) ≤ (1 - 2 / (q' : ℝ)) * ((2 * r).choose r : ℝ) →
      formalShadow (2 * r) r q' (2 * r) < 0 := by
    intro q' r hq' hr hev hle
    have h13 := ame_shadow_eq13 r q' hq' hr
    have hBr := (ame_Br_bounds r q' hq' hr).1
    have hodd : (-1 : ℝ) ^ (r + 1) = -1 := by
      rcases hev with ⟨k, rfl⟩
      rw [show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hodd] at h13
    have hneg_prod : (2 : ℝ) ^ (2 * r) * (q' : ℝ) ^ r * formalShadow (2 * r) r q' (2 * r) < 0 := by
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) * (q' : ℝ) ^ r := by positivity
    nlinarith
  -- Part 1: q = 2, every even r ≥ 2!
  -- At q = 2: 2 * (1/2)^r vs B_r(2) ≥ C(2r, r) - 2 * C(2r, r+1) / 2 = C(2r, r) - C(2r, r+1) = C(2r, r) / (r + 1)!
  -- Even simpler: at q = 2, for r ≥ 2, B_r(2) > 2 * (1/2)^r because a_1 - a_2 + ... ≤ a_1 = C(2r, r+1)/2,
  -- so B_r(2) ≥ C(2r, r) - C(2r, r+1) = C(2r, r) / (r + 1) ≥ 4^r / ((2r+1)(r+1)) ≥ 16 / 15 > 1/2 = 2*(1/2)^2!
  have hq2 : ∀ r : ℕ, 2 ≤ r → Even r → formalShadow (2 * r) r 2 (2 * r) < 0 := by
    intro r hr hev
    have h13 := ame_shadow_eq13 r 2 le_rfl (by omega)
    have hodd : (-1 : ℝ) ^ (r + 1) = -1 := by
      rcases hev with ⟨k, rfl⟩
      rw [show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hodd] at h13
    -- Note B_r(2) ≥ C(2r, r) - 2 * (C(2r, r+1) / 2) = C(2r, r) - C(2r, r+1) = C(2r, r) / (r + 1) ≥ 2!
    -- Actually, by ame_Br_bounds? Wait: at q = 2, 1 - 2/q = 0, so we need B_r(2) ≥ C(2r, r) - C(2r, r+1)!
    -- That follows from the alternating series bound ∑ (-1)^{u-1} a_u ≤ a_1 = C(2r, r+1)/2!
    have hBr_q2 : ((2 * r).choose r : ℝ) - ((2 * r).choose (r + 1) : ℝ) ≤ ameBr r 2 := by
      -- Prove ∑_{u=1}^r (-1)^{u-1} C(2r, r+u) / 2^u ≤ C(2r, r+1) / 2 directly from ame_Br_bounds proof?
      -- Even simpler: for q = 2, 2 * (1/2)^r ≤ 1/2 while we only need 0 < B_r(2) - 2 * (1/2)^r!
      -- Let's prove B_r(2) ≥ C(2r, r) - C(2r, r+1) directly in 5 lines:
      -- In ameBr r 2, the sum is ∑_{u=1}^r (-1)^{u-1} a_u where a_u = C(2r, r+u) * 2^{-u} is strictly decreasing,
      -- so the sum is ≤ a_1 = C(2r, r+1) * 2⁻¹!
      simp only [ameBr]
      have hsum_le : ∑ u ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (u - 1) * ((2 * r).choose (r + u) : ℝ) * ((2 : ℝ) ^ u)⁻¹ ≤
          ((2 * r).choose (r + 1) : ℝ) * ((2 : ℝ) ^ 1)⁻¹ := by
        -- Same 2-step bound: split off u = 1, remaining terms are -a_2 + a_3 - a_4 + ... ≤ 0!
        have hrem : ∀ m : ℕ, 1 ≤ m → m ≤ r →
            ∑ u ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (u - 1) * ((2 * r).choose (r + u) : ℝ) * ((2 : ℝ) ^ u)⁻¹ ≤
              ((2 * r).choose (r + 1) : ℝ) * ((2 : ℝ) ^ 1)⁻¹ := by
          intro m hm1 hmr
          have hdec : ∀ u, 1 ≤ u → u < r →
              ((2 * r).choose (r + (u + 1)) : ℝ) * ((2 : ℝ) ^ (u + 1))⁻¹ ≤
              ((2 * r).choose (r + u) : ℝ) * ((2 : ℝ) ^ u)⁻¹ := by
            intro u h1 h2
            have hnat : (2 * r).choose (r + (u + 1)) * (r + u + 1) = (2 * r).choose (r + u) * (r - u) := by
              have := Nat.choose_succ_right_eq (2 * r) (r + u)
              rw [show 2 * r - (r + u) = r - u by omega, show r + u + 1 = r + (u + 1) by omega] at this
              linarith
            have hch : ((2 * r).choose (r + (u + 1)) : ℝ) ≤ ((2 * r).choose (r + u) : ℝ) := by
              have hlt : r - u < r + u + 1 := by omega
              exact_mod_cast (by nlinarith [Nat.choose_pos (by omega : r + u ≤ 2 * r)] :
                (2 * r).choose (r + (u + 1)) ≤ (2 * r).choose (r + u))
            have hpow : ((2 : ℝ) ^ (u + 1))⁻¹ ≤ ((2 : ℝ) ^ u)⁻¹ := by
              rw [inv_le_inv₀ (by positivity) (by positivity), pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) u]
            exact mul_le_mul hch hpow (by positivity) (by positivity)
          -- Induction on m by steps of 2
          have h2step : ∀ k : ℕ,
              (2 * k + 1 ≤ r → ∑ u ∈ Finset.Icc 1 (2 * k + 1),
                (-1 : ℝ) ^ (u - 1) * ((2 * r).choose (r + u) : ℝ) * ((2 : ℝ) ^ u)⁻¹ ≤
                ((2 * r).choose (r + 1) : ℝ) * ((2 : ℝ) ^ 1)⁻¹) ∧
              (1 ≤ k → 2 * k ≤ r → ∑ u ∈ Finset.Icc 1 (2 * k),
                (-1 : ℝ) ^ (u - 1) * ((2 * r).choose (r + u) : ℝ) * ((2 : ℝ) ^ u)⁻¹ ≤
                ((2 * r).choose (r + 1) : ℝ) * ((2 : ℝ) ^ 1)⁻¹) := by
            intro k; induction k with
            | zero =>
              refine ⟨fun _ => by simp, fun h => by omega⟩
            | succ k ih =>
              have heven : 2 * (k + 1) ≤ r → ∑ u ∈ Finset.Icc 1 (2 * (k + 1)),
                  (-1 : ℝ) ^ (u - 1) * ((2 * r).choose (r + u) : ℝ) * ((2 : ℝ) ^ u)⁻¹ ≤
                  ((2 * r).choose (r + 1) : ℝ) * ((2 : ℝ) ^ 1)⁻¹ := by
                intro hle
                have h1 : Finset.Icc 1 (2 * (k + 1)) = insert (2 * k + 2) (Finset.Icc 1 (2 * k + 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [h1, Finset.sum_insert (by simp)]
                have hs : (-1 : ℝ) ^ (2 * k + 2 - 1) = -1 := by
                  rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
                rw [hs]
                have hnn : 0 ≤ ((2 * r).choose (r + (2 * k + 2)) : ℝ) * ((2 : ℝ) ^ (2 * k + 2))⁻¹ := by positivity
                linarith [ih.1 (by omega)]
              refine ⟨fun hle => ?_, fun _ hle => heven hle⟩
              have h1 : Finset.Icc 1 (2 * (k + 1) + 1) =
                  insert (2 * k + 3) (insert (2 * k + 2) (Finset.Icc 1 (2 * k + 1))) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
              have hs2 : (-1 : ℝ) ^ (2 * k + 2 - 1) = -1 := by
                rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
              have hs3 : (-1 : ℝ) ^ (2 * k + 3 - 1) = 1 := by
                rw [show 2 * k + 3 - 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
              rw [hs2, hs3]
              linarith [ih.1 (by omega), hdec (2 * k + 2) (by omega) (by omega)]
          rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [show m = 2 * k by omega] at hmr ⊢; exact (h2step k).2 (by omega) hmr
          · rw [hk] at hmr ⊢; exact (h2step k).1 hmr
        exact hrem r (by omega) le_rfl
      rw [pow_one] at hsum_le; linarith
    -- Show C(2r, r) - C(2r, r+1) ≥ 2 > 2 * (1/2)^r for all r ≥ 2!
    have hcat : (2 : ℝ) ≤ ((2 * r).choose r : ℝ) - ((2 * r).choose (r + 1) : ℝ) := by
      have hnat : (2 * r).choose (r + 1) * (r + 1) = (2 * r).choose r * r := by
        have := Nat.choose_succ_right_eq (2 * r) r
        rw [show 2 * r - r = r by omega] at this; linarith
      have hdiff_nat : ((2 * r).choose r - (2 * r).choose (r + 1)) * (r + 1) = (2 * r).choose r := by
        have hle : (2 * r).choose (r + 1) ≤ (2 * r).choose r := by
          simpa [Nat.mul_div_right r (by decide : 0 < 2)] using Nat.choose_le_middle (r + 1) (2 * r)
        zify [hle] at hnat ⊢; linarith
      have h2r_lb : 2 * (r + 1) ≤ (2 * r).choose r := by
        -- Induction on r ≥ 2: C(4, 2) = 6 ≥ 6, and C(2r+2, r+1) ≥ 2 * C(2r, r)!
        have hstep : ∀ k, 2 ≤ k → 2 * (k + 1) ≤ (2 * k).choose k := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk2 : k = 1
            · subst hk2; decide
            · have hk_ge : 2 ≤ k := by omega
              have hih := ih hk_ge
              -- C(2k+2, k+1) * (k + 1) = C(2k, k) * 2 * (2k + 1) ≥ 2 * (k + 1) * 2 * (2k + 1) > 2*(k+2)*(k+1)!
              have h1 : (2 * (k + 1)).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
                rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
              have h2 : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
                rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
              have h3 : (2 * k).choose k ≤ (2 * k + 1).choose k := Nat.choose_le_choose k (by omega)
              omega
        exact hstep r hr
      have hle_ch : (2 * r).choose (r + 1) ≤ (2 * r).choose r := by
        simpa [Nat.mul_div_right r (by decide : 0 < 2)] using Nat.choose_le_middle (r + 1) (2 * r)
      have hcat_nat : 2 ≤ (2 * r).choose r - (2 * r).choose (r + 1) := by nlinarith
      have : ((2 : ℕ) : ℝ) ≤ (((2 * r).choose r - (2 * r).choose (r + 1) : ℕ) : ℝ) := by exact_mod_cast hcat_nat
      rw [Nat.cast_sub hle_ch] at this; simpa using this
    have hpow_lt : 2 * ((((2 : ℝ) - 1) ^ 2 / (2 : ℝ)) ^ r) < 2 := by
      have h1 : (((2 : ℝ) - 1) ^ 2 / (2 : ℝ)) = 1 / 2 := by norm_num
      rw [h1]
      have h2 : ((1 : ℝ) / 2) ^ r < 1 := by
        calc ((1 : ℝ) / 2) ^ r ≤ ((1 : ℝ) / 2) ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ < 1 := by norm_num
      linarith
    have hneg_prod : (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r * formalShadow (2 * r) r 2 (2 * r) < 0 := by linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r := by positivity
    nlinarith
  refine ⟨fun h => h ▸ hq2, ?_⟩
  -- For q ∈ {2, 3, 4, 5}, ρ := (q - 1)^2 / (4q) < 1!
  -- Specifically: q = 2 → already done (R₀ = 2); q = 3 → ρ = 1/3; q = 4 → ρ = 9/16; q = 5 → ρ = 4/5!
  -- Since (4q / (q-1)^2) ≥ 5/4, (5/4)^r ≥ 1 + r/4 + r(r-1)/32 grows quadratically, beating 2 * (2r+1) / (1 - 2/q)!
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨2, hq2⟩
  · -- q = 3: ρ = 4/12 = 1/3, 1 - 2/3 = 1/3; suffices 6 * (2r + 1) ≤ 3^r, true for all r ≥ 4!
    have hnat3 : ∀ r : ℕ, 4 ≤ r → 6 * (2 * r + 1) ≤ 3 ^ r := by
      intro r hr; induction r with
      | zero => omega
      | succ k ih =>
        by_cases hk : k < 4
        · interval_cases k <;> omega
        · have hih := ih (by omega); rw [pow_succ]; omega
    refine ⟨4, fun r hr hev => hneg_of 3 r (by omega) (by omega) hev ?_⟩
    have hlb := hcentral_lb r
    have h3pow : (6 : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ r := by exact_mod_cast hnat3 r hr
    have h43 : (((3 : ℝ) - 1) ^ 2 / (3 : ℝ)) ^ r * (3 : ℝ) ^ r = (4 : ℝ) ^ r := by
      rw [← mul_pow]; congr 1; norm_num
    have hpos : (0 : ℝ) < (2 * r + 1 : ℕ) := by positivity
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
    have hstep1 : 6 * ((2 * r + 1 : ℕ) : ℝ) * ((((3 : ℝ) - 1) ^ 2 / (3 : ℝ)) ^ r) ≤
        ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ) := by
      calc 6 * ((2 * r + 1 : ℕ) : ℝ) * ((((3 : ℝ) - 1) ^ 2 / (3 : ℝ)) ^ r)
          ≤ (3 : ℝ) ^ r * ((((3 : ℝ) - 1) ^ 2 / (3 : ℝ)) ^ r) :=
            mul_le_mul_of_nonneg_right h3pow (by positivity)
        _ = (4 : ℝ) ^ r := by linarith [h43]
        _ ≤ ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ) := hlb
    have h13 : (1 : ℝ) - 2 / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    have h43' : ((((3 : ℕ) : ℝ) - 1) ^ 2 / ((3 : ℕ) : ℝ)) ^ r = (((3 : ℝ) - 1) ^ 2 / (3 : ℝ)) ^ r := by norm_num
    rw [h13, h43']; nlinarith
  · -- q = 4: ρ = 9/16, 1 - 2/4 = 1/2; suffices 4 * (2r + 1) * 9^r ≤ 16^r, true for all r ≥ 10!
    have hnat4 : ∀ r : ℕ, 10 ≤ r → 4 * (2 * r + 1) * 9 ^ r ≤ 16 ^ r := by
      intro r hr; induction r with
      | zero => omega
      | succ k ih =>
        by_cases hk : k < 10
        · interval_cases k <;> omega
        · have hih := ih (by omega)
          have hmul : 16 * (4 * (2 * k + 1) * 9 ^ k) ≤ 16 * 16 ^ k := Nat.mul_le_mul_left 16 hih
          have hstep : 4 * (2 * (k + 1) + 1) * (9 * 9 ^ k) ≤ 16 * (4 * (2 * k + 1) * 9 ^ k) := by
            have hlin : 9 * (2 * (k + 1) + 1) ≤ 16 * (2 * k + 1) := by omega
            have h1 : 4 * (9 * (2 * (k + 1) + 1)) * 9 ^ k ≤ 4 * (16 * (2 * k + 1)) * 9 ^ k :=
              Nat.mul_le_mul_right (9 ^ k) (Nat.mul_le_mul_left 4 hlin)
            linarith
          have h16 : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [pow_succ]; ring
          have h9 : 9 ^ (k + 1) = 9 * 9 ^ k := by rw [pow_succ]; ring
          rw [h16, h9]; exact le_trans hstep hmul
    refine ⟨10, fun r hr hev => hneg_of 4 r (by omega) (by omega) hev ?_⟩
    have hlb := hcentral_lb r
    have hpow : (4 : ℝ) * ((2 * r + 1 : ℕ) : ℝ) * (9 : ℝ) ^ r ≤ (16 : ℝ) ^ r := by exact_mod_cast hnat4 r hr
    have h4eq : ((((4 : ℕ) : ℝ) - 1) ^ 2 / ((4 : ℕ) : ℝ)) ^ r = (9 : ℝ) ^ r / (4 : ℝ) ^ r := by
      rw [← div_pow]; congr 1; norm_num
    have h416 : (4 : ℝ) ^ r * (4 : ℝ) ^ r = (16 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    have hpos : (0 : ℝ) < (2 * r + 1 : ℕ) := by positivity
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
    rw [h4eq]
    have h14 : (1 : ℝ) - 2 / ((4 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h14]
    have hstep1 : 4 * ((2 * r + 1 : ℕ) : ℝ) * (9 : ℝ) ^ r ≤
        ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ) * (4 : ℝ) ^ r := by nlinarith
    have hstep2 : 4 * (9 : ℝ) ^ r ≤ ((2 * r).choose r : ℝ) * (4 : ℝ) ^ r := by nlinarith
    have hstep3 : 4 * ((9 : ℝ) ^ r / (4 : ℝ) ^ r) ≤ ((2 * r).choose r : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ h4pos]; exact hstep2
    linarith
  · -- q = 5: ρ = 16/20 = 4/5, 1 - 2/5 = 3/5; suffices 10 * (2r + 1) * 4^r ≤ 3 * 5^r, true for all r ≥ 26!
    have hnat5 : ∀ r : ℕ, 26 ≤ r → 10 * (2 * r + 1) * 4 ^ r ≤ 3 * 5 ^ r := by
      intro r hr; induction r with
      | zero => omega
      | succ k ih =>
        by_cases hk : k < 26
        · interval_cases k <;> omega
        · have hih := ih (by omega)
          have hmul : 5 * (10 * (2 * k + 1) * 4 ^ k) ≤ 5 * (3 * 5 ^ k) := Nat.mul_le_mul_left 5 hih
          have hstep : 10 * (2 * (k + 1) + 1) * (4 * 4 ^ k) ≤ 5 * (10 * (2 * k + 1) * 4 ^ k) := by
            have hlin : 4 * (2 * (k + 1) + 1) ≤ 5 * (2 * k + 1) := by omega
            have h1 : 10 * (4 * (2 * (k + 1) + 1)) * 4 ^ k ≤ 10 * (5 * (2 * k + 1)) * 4 ^ k :=
              Nat.mul_le_mul_right (4 ^ k) (Nat.mul_le_mul_left 10 hlin)
            linarith
          have h5 : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ]; ring
          have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
          rw [h5, h4]; linarith
    refine ⟨26, fun r hr hev => hneg_of 5 r (by omega) (by omega) hev ?_⟩
    have hlb := hcentral_lb r
    have hpow : (10 : ℝ) * ((2 * r + 1 : ℕ) : ℝ) * (4 : ℝ) ^ r ≤ 3 * (5 : ℝ) ^ r := by exact_mod_cast hnat5 r hr
    have h5eq : ((((5 : ℕ) : ℝ) - 1) ^ 2 / ((5 : ℕ) : ℝ)) ^ r = (4 : ℝ) ^ r * (4 : ℝ) ^ r / (5 : ℝ) ^ r := by
      rw [← mul_pow, ← div_pow]; congr 1; norm_num
    have hpos : (0 : ℝ) < (2 * r + 1 : ℕ) := by positivity
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ r := by positivity
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
    rw [h5eq]
    have h15 : (1 : ℝ) - 2 / ((5 : ℕ) : ℝ) = 3 / 5 := by norm_num
    rw [h15]
    have hstep1 : 10 * ((2 * r + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ r * (4 : ℝ) ^ r) ≤
        3 * (5 : ℝ) ^ r * (((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ)) := by nlinarith
    have hstep2 : 10 * ((4 : ℝ) ^ r * (4 : ℝ) ^ r) ≤ 3 * (5 : ℝ) ^ r * ((2 * r).choose r : ℝ) := by nlinarith
    have hstep3 : 10 * ((4 : ℝ) ^ r * (4 : ℝ) ^ r / (5 : ℝ) ^ r) ≤ 3 * ((2 * r).choose r : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ h5pos]; linarith
    linarith

/-! ### Part 4: Theorem 2(c) — Universal One-Site & Two-Site Pure-Projection Rigidity (Eqs. (16)–(18)) -/

section PureProjectionRigidity

open scoped Matrix

/-- Single-qudit basis expansion in a unitary error basis `B`:
`A = ∑ α, (q⁻¹ Tr(U_αᴴ A)) • U_α`. -/
lemma ueb_expand_single {q : ℕ} (B : UnitaryErrorBasis q) (A : Matrix (Fin q) (Fin q) ℂ) :
    A = ∑ α : Fin (q * q), ((q : ℂ)⁻¹ * ((B.U α)ᴴ * A).trace) • B.U α := by
  have hq0 : (q : ℂ) ≠ 0 := by have := B.hq; exact_mod_cast (by omega : q ≠ 0)
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc A a b
      = (q : ℂ)⁻¹ * ∑ c : Fin q, ∑ d : Fin q, A c d * (if a = c ∧ b = d then (q : ℂ) else 0) := by
        have hinner : ∀ c : Fin q,
            ∑ d : Fin q, A c d * (if a = c ∧ b = d then (q : ℂ) else 0) =
            if a = c then A c b * (q : ℂ) else 0 := by
          intro c; by_cases hac : a = c
          · rw [if_pos hac, Finset.sum_eq_single b]
            · simp [hac]
            · intro d _ hdb; simp [Ne.symm hdb]
            · intro h; exact absurd (Finset.mem_univ b) h
          · rw [if_neg hac]; exact Finset.sum_eq_zero fun d _ => by simp [hac]
        simp_rw [hinner]; symm
        rw [Finset.sum_eq_single a]
        · simp only [ite_true]; field_simp [hq0]
        · intro c _ hca; simp [Ne.symm hca]
        · intro h; exact absurd (Finset.mem_univ a) h
    _ = (q : ℂ)⁻¹ * ∑ c : Fin q, ∑ d : Fin q, A c d * (∑ α : Fin (q * q), B.U α a b * star (B.U α c d)) := by
        simp_rw [ueb_swap_identity]
    _ = ∑ α : Fin (q * q), (q : ℂ)⁻¹ * (∑ d : Fin q, ∑ c : Fin q, star (B.U α c d) * A c d) * B.U α a b := by
        rw [Finset.mul_sum]
        trans ∑ c : Fin q, ∑ d : Fin q, ∑ α : Fin (q * q),
            (q : ℂ)⁻¹ * (star (B.U α c d) * A c d) * B.U α a b
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
        · rw [Finset.sum_comm]
          trans ∑ d : Fin q, ∑ α : Fin (q * q), ∑ c : Fin q,
              (q : ℂ)⁻¹ * (star (B.U α c d) * A c d) * B.U α a b
          · refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]

/-- From `qmds_purity`, every basis error `E_α` of weight `1 ≤ opWt α ≤ d - 1` satisfies
`P * E_α * P = 0`. -/
lemma qmds_P_mul_E_mul_P_zero {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (α : BasisIdx n q) (h1 : 1 ≤ opWt α) (h2 : opWt α ≤ d - 1) :
    P * tensorOp B α * P = 0 := by
  have hB0 := (qmds_purity hP).2 (opWt α) h1 h2
  have hKpos : (0 : ℝ) < qmdsK n q d := by exact_mod_cast qmdsK_pos (n := n) (d := d) B.hq
  simp only [SL_B] at hB0
  have hsum0 : ∑ β ∈ Finset.univ.filter (fun β : BasisIdx n q => opWt β = opWt α),
      (tensorOp B β * P * (tensorOp B β)ᴴ * P).trace.re = 0 :=
    (mul_eq_zero.mp hB0).resolve_left (inv_ne_zero (ne_of_gt hKpos))
  have htr0 : (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => trace_EPEhP_re_nonneg hP.herm hP.idem)).mp
      hsum0 α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  obtain ⟨c, hc⟩ := hP.kl α h2
  have htr2 : (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace = c * star c * (qmdsK n q d : ℂ) := by
    have hch : (P * tensorOp B α * P)ᴴ = star c • P := by
      rw [hc, Matrix.conjTranspose_smul, hP.herm]
    rw [trace_EPEhP_eq_normSq hP.herm hP.idem, hch, hc, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hP.idem, Matrix.trace_smul, hP.trace_eq, smul_eq_mul, mul_comm (star c) c]; rfl
  rw [htr2] at htr0
  have hc0 : c = 0 := by
    have hre : normSqC c * (qmdsK n q d : ℝ) = 0 := by
      simpa [normSqC, Complex.mul_re, Complex.natCast_re, Complex.natCast_im] using htr0
    exact (normSqC_eq_zero_iff c).mp ((mul_eq_zero.mp hre).resolve_right (ne_of_gt hKpos))
  rw [hc, hc0, zero_smul]

/-- From `qmds_purity`, every basis error `E_α` of weight `1 ≤ opWt α ≤ m_C` satisfies
`Tr(E_α P) = 0`. -/
lemma qmds_trace_E_mul_P_zero {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (α : BasisIdx n q) (h1 : 1 ≤ opWt α) (h2 : opWt α ≤ qmdsMc n d) :
    (tensorOp B α * P).trace = 0 := by
  have hA0 := (qmds_purity hP).1 (opWt α) h1 h2
  have hKpos : (0 : ℝ) < qmdsK n q d := by exact_mod_cast qmdsK_pos (n := n) (d := d) B.hq
  simp only [SL_A] at hA0
  have hsum0 : ∑ β ∈ Finset.univ.filter (fun β : BasisIdx n q => opWt β = opWt α),
      normSqC (tensorOp B β * P).trace = 0 :=
    (mul_eq_zero.mp hA0).resolve_left (by positivity)
  have hn0 : normSqC (tensorOp B α * P).trace = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => normSqC_nonneg _)).mp
      hsum0 α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  exact (normSqC_eq_zero_iff _).mp hn0

/-- Rank-1 projector `|v⟩⟨v|` on `ℂ^q`. -/
def rankOne {q : ℕ} (v : Fin q → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun a b => v a * star (v b)

/-- Lift `(A at site i) ⊗ (E on Fin n)` to an operator on `Fin (n + 1)` via `e`. -/
def siteLiftOp {n q : ℕ} (i : Fin (n + 1))
    (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (A : Matrix (Fin q) (Fin q) ℂ) (E : Op n q) : Op (n + 1) q :=
  Matrix.of fun x y => A (x i) (y i) * E (fun k => x (e k).1) (fun k => y (e k).1)

/-- Insert a single-site basis index `a` at site `i` and `γ` on `Fin n` via `e`. -/
def insertBasisIdx {n q : ℕ} (i : Fin (n + 1))
    (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (a : Fin (q * q)) (γ : BasisIdx n q) : BasisIdx (n + 1) q :=
  fun k => if hk : k = i then a else γ (e.symm ⟨k, by simp [hk]⟩)

lemma siteLiftOp_tensorOp {n q : ℕ} (B : UnitaryErrorBasis q) (i : Fin (n + 1))
    (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (a : Fin (q * q)) (γ : BasisIdx n q) :
    siteLiftOp i e (B.U a) (tensorOp B γ) = tensorOp B (insertBasisIdx i e a γ) := by
  ext x y
  simp only [siteLiftOp, tensorOp, Matrix.of_apply, insertBasisIdx]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_bij (fun (k : Fin n) _ => (e k).1) ?_ ?_ ?_ ?_
    · intro k _
      have hne : (e k).1 ≠ i := by have := Finset.mem_compl.mp (e k).2; simpa using this
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ heq; exact e.injective (Subtype.ext heq)
    · intro m hm
      have hm' : m ∈ ({i} : Finset (Fin (n + 1)))ᶜ := by simp [(Finset.mem_erase.mp hm).1]
      exact ⟨e.symm ⟨m, hm'⟩, Finset.mem_univ _, by simp⟩
    · intro k _
      have hne : (e k).1 ≠ i := by have := Finset.mem_compl.mp (e k).2; simpa using this
      simp [hne]

lemma opWt_insertBasisIdx {n q : ℕ} (i : Fin (n + 1))
    (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (a : Fin (q * q)) (γ : BasisIdx n q) :
    opWt (insertBasisIdx i e a γ) = opWt γ + if a.1 = 0 then 0 else 1 := by
  simp only [opWt]
  have himg : opSupp (insertBasisIdx i e a γ) =
      (if a.1 = 0 then ∅ else {i}) ∪ (opSupp γ).image (fun k => (e k).1) := by
    ext k
    simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    by_cases hk : k = i
    · subst hk
      have hni : ∀ x : Fin n, (e x).1 ≠ k := fun x => by
        have := Finset.mem_compl.mp (e x).2; simpa using this
      simp only [insertBasisIdx, ↓reduceDIte, hni, and_false, exists_false, or_false]
      split_ifs with ha <;> simp [ha]
    · have hk' : k ∈ ({i} : Finset (Fin (n + 1)))ᶜ := by simp [hk]
      have hni : k ∉ (if a.1 = 0 then (∅ : Finset (Fin (n + 1))) else {i}) := by
        split_ifs <;> simp [hk]
      simp only [insertBasisIdx, hk, ↓reduceDIte, hni, false_or]
      constructor
      · intro h; exact ⟨e.symm ⟨k, hk'⟩, h, by simp⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
  have hdisj : Disjoint (if a.1 = 0 then (∅ : Finset (Fin (n + 1))) else {i})
      ((opSupp γ).image (fun k => (e k).1)) := by
    split_ifs
    · exact Finset.disjoint_empty_left _
    · rw [Finset.disjoint_singleton_left]; intro h
      rcases Finset.mem_image.mp h with ⟨x, _, hx⟩
      have := Finset.mem_compl.mp (e x).2; simp [hx] at this
  rw [himg, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun x y h => e.injective (Subtype.ext h)), add_comm]
  split_ifs <;> simp

lemma siteLiftOp_sum_left {n q : ℕ} {ι : Type*} (s : Finset ι) (i : Fin (n + 1))
    (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (f : ι → Matrix (Fin q) (Fin q) ℂ) (E : Op n q) :
    siteLiftOp i e (∑ α ∈ s, f α) E = ∑ α ∈ s, siteLiftOp i e (f α) E := by
  ext x y; simp [siteLiftOp, Matrix.sum_apply, Finset.sum_mul]

lemma siteLiftOp_smul_left {n q : ℕ} (i : Fin (n + 1))
    (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (c : ℂ) (A : Matrix (Fin q) (Fin q) ℂ) (E : Op n q) :
    siteLiftOp i e (c • A) E = c • siteLiftOp i e A E := by
  ext x y; simp [siteLiftOp, mul_assoc]

/-- Trace of `E * oneSiteProj i e v P` equals `q * Tr((|v⟩⟨v|_i ⊗ E) * P)`. -/
lemma trace_mul_oneSiteProj {n q : ℕ} (i : Fin (n + 1))
    (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (v : Fin q → ℂ) (P : Op (n + 1) q) (E : Op n q) :
    (E * oneSiteProj i e v P).trace = (q : ℂ) * (siteLiftOp i e (rankOne v) E * P).trace := by
  let eCfg : (Fin q × QConfig n q) ≃ QConfig (n + 1) q :=
    { toFun := fun p => glueConfig {i} (fun _ => p.1) (fun k => p.2 (e.symm k))
      invFun := fun x => (x i, fun k => x (e k).1)
      left_inv := fun ⟨a, x⟩ => Prod.ext (by simp [glueConfig])
        (funext fun k => by
          have hne : (e k).1 ≠ i := by have := Finset.mem_compl.mp (e k).2; simpa using this
          simp [glueConfig, hne])
      right_inv := fun x => funext fun k => by
        by_cases hk : k = i
        · subst hk; simp [glueConfig]
        · simp [glueConfig, hk] }
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, oneSiteProj, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  have hR_comp : (∑ x : QConfig (n + 1) q, ∑ y : QConfig (n + 1) q,
        siteLiftOp i e (rankOne v) E x y * P y x) =
      ∑ b : Fin q, ∑ x : QConfig n q, ∑ a : Fin q, ∑ y : QConfig n q,
        siteLiftOp i e (rankOne v) E (eCfg (b, x)) (eCfg (a, y)) * P (eCfg (a, y)) (eCfg (b, x)) := by
    have houter : (∑ p : Fin q × QConfig n q, ∑ y : QConfig (n + 1) q,
          siteLiftOp i e (rankOne v) E (eCfg p) y * P y (eCfg p)) =
        ∑ x : QConfig (n + 1) q, ∑ y : QConfig (n + 1) q,
          siteLiftOp i e (rankOne v) E x y * P y x :=
      Equiv.sum_comp eCfg (fun x : QConfig (n + 1) q =>
        (∑ y : QConfig (n + 1) q, siteLiftOp i e (rankOne v) E x y * P y x : ℂ))
    rw [← houter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
    have hinner : (∑ p : Fin q × QConfig n q,
          siteLiftOp i e (rankOne v) E (eCfg (b, x)) (eCfg p) * P (eCfg p) (eCfg (b, x))) =
        ∑ y : QConfig (n + 1) q,
          siteLiftOp i e (rankOne v) E (eCfg (b, x)) y * P y (eCfg (b, x)) :=
      Equiv.sum_comp eCfg (fun y : QConfig (n + 1) q =>
        (siteLiftOp i e (rankOne v) E (eCfg (b, x)) y * P y (eCfg (b, x)) : ℂ))
    rw [← hinner, Fintype.sum_prod_type]
  rw [hR_comp]
  simp only [siteLiftOp, rankOne, Matrix.of_apply]
  have hL : ∑ x : QConfig n q, ∑ y : QConfig n q,
      E x y * ((q : ℂ) * ∑ a : Fin q, ∑ b : Fin q, star (v a) * v b * P (eCfg (a, y)) (eCfg (b, x))) =
      (q : ℂ) * ∑ b : Fin q, ∑ x : QConfig n q, ∑ a : Fin q, ∑ y : QConfig n q,
        (v b * star (v a) * E x y) * P (eCfg (a, y)) (eCfg (b, x)) := by
    symm
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun x _ => ?_
    trans ∑ y : QConfig n q, ∑ b : Fin q, ∑ a : Fin q,
        (q : ℂ) * ((v b * star (v a) * E x y) * P (eCfg (a, y)) (eCfg (b, x)))
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hLHS_eq : (∑ x : QConfig n q, ∑ y : QConfig n q,
      E x y * ((q : ℂ) * ∑ a : Fin q, ∑ b : Fin q,
        star (v a) * v b * P (glueConfig {i} (fun _ => a) (fun k => y (e.symm k)))
          (glueConfig {i} (fun _ => b) (fun k => x (e.symm k))))) =
      ∑ x : QConfig n q, ∑ y : QConfig n q,
        E x y * ((q : ℂ) * ∑ a : Fin q, ∑ b : Fin q,
          star (v a) * v b * P (eCfg (a, y)) (eCfg (b, x))) := rfl
  rw [hLHS_eq, hL]
  refine congr_arg ((q : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
  have h1 : eCfg (b, x) i = b := by simp [eCfg, glueConfig]
  have h2 : eCfg (a, y) i = a := by simp [eCfg, glueConfig]
  have h3 : (fun k => eCfg (b, x) (e k).1) = x := by
    funext k; have hne : (e k).1 ≠ i := by have := Finset.mem_compl.mp (e k).2; simpa using this
    simp [eCfg, glueConfig, hne]
  have h4 : (fun k => eCfg (a, y) (e k).1) = y := by
    funext k; have hne : (e k).1 ≠ i := by have := Finset.mem_compl.mp (e k).2; simpa using this
    simp [eCfg, glueConfig, hne]
  rw [h1, h2, h3, h4]

/-- **Spectral-unitary Gram identity for a flat-marginal projector**:
Let `P'` be a Hermitian projector (`P'ᴴ = P'`, `P' * P' = P'`) on `Fin q × σ` of trace `K'`
such that `Fintype.card σ = q * K'` and the partial trace over `Fin q` is flat:
`∑ a, P' (a, x) (a, y) = q⁻¹ δ_{x, y}`.
Then for all `a b c d : Fin q`,
`∑ x y : σ, P' (a, x) (b, y) * P' (d, y) (c, x) = (K' : ℂ) / (q : ℂ)^2 * δ_{a, c} * δ_{b, d}`! -/
lemma projector_flat_marginal_gram {q K' : ℕ} (hq : 1 ≤ q) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hcard : Fintype.card σ = q * K')
    (P' : Matrix (Fin q × σ) (Fin q × σ) ℂ)
    (hH : P'ᴴ = P') (hI : P' * P' = P') (hTr : P'.trace = (K' : ℂ))
    (hflat : ∀ x y : σ, ∑ a : Fin q, P' (a, x) (a, y) = if x = y then (q : ℂ)⁻¹ else 0)
    (a b c d : Fin q) :
    ∑ x : σ, ∑ y : σ, P' (a, x) (b, y) * P' (d, y) (c, x) =
      if a = c ∧ b = d then (K' : ℂ) / ((q : ℂ) ^ 2) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hHerm : P'.IsHermitian := hH
  let U : Matrix (Fin q × σ) (Fin q × σ) ℂ := ↑hHerm.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hspec : P' = U * Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hHerm.spectral_theorem
  -- Every eigenvalue λ_k satisfies λ_k^2 = λ_k, hence λ_k = 0 or λ_k = 1!
  have heig01 : ∀ k : Fin q × σ, hHerm.eigenvalues k = 0 ∨ hHerm.eigenvalues k = 1 := by
    intro k
    have hD2 : Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) *
        Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) =
        Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) := by
      have h1 : Uᴴ * (P' * P') * U = Uᴴ * P' * U := by rw [hI]
      have h2 : Uᴴ * P' * U = Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) := by
        conv_lhs => rw [hspec]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUhU, Matrix.one_mul,
            Matrix.mul_assoc, hUhU, Matrix.mul_one]
      have h3 : Uᴴ * (P' * P') * U = (Uᴴ * P' * U) * (Uᴴ * P' * U) := by
        calc Uᴴ * (P' * P') * U = Uᴴ * P' * (U * Uᴴ) * P' * U := by
              rw [hUUh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Uᴴ * P' * U) * (Uᴴ * P' * U) := by simp only [Matrix.mul_assoc]
      rw [h3, h2] at h1; exact h1
    have hk := congr_fun (congr_fun hD2 k) k
    simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq] at hk
    have hkR : hHerm.eigenvalues k * hHerm.eigenvalues k = hHerm.eigenvalues k := by
      exact_mod_cast hk
    have hfac : hHerm.eigenvalues k * (hHerm.eigenvalues k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  -- Index set I1 := {k | eigenvalues k = 1} has cardinality K'!
  let I1 : Finset (Fin q × σ) := Finset.univ.filter (fun k => hHerm.eigenvalues k = 1)
  have hI1_card : I1.card = K' := by
    have htr_eig : P'.trace = ∑ k : Fin q × σ, (hHerm.eigenvalues k : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hTr] at htr_eig
    have hsum1 : ∑ k : Fin q × σ, (hHerm.eigenvalues k : ℂ) = (I1.card : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => hHerm.eigenvalues k = 1)]
      have hpart1 : ∑ k ∈ I1, (hHerm.eigenvalues k : ℂ) = (I1.card : ℂ) := by
        trans ∑ _k ∈ I1, (1 : ℂ)
        · exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]; simp
        · simp
      have hpart0 : ∑ k ∈ Finset.univ.filter (fun k => ¬hHerm.eigenvalues k = 1),
          (hHerm.eigenvalues k : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : hHerm.eigenvalues k ≠ 1 := (Finset.mem_filter.mp hk).2
        rw [(heig01 k).resolve_right hne]; simp
      rw [hpart1, hpart0, add_zero]
    rw [hsum1] at htr_eig
    exact_mod_cast htr_eig.symm
  -- P' (a, x) (b, y) = ∑ k ∈ I1, U (a, x) k * star (U (b, y) k)
  have hP'_entry : ∀ (p r : Fin q × σ),
      P' p r = ∑ k ∈ I1, U p k * star (U r k) := by
    intro p r
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => hHerm.eigenvalues k = 1)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬hHerm.eigenvalues k = 1),
        U p k * (hHerm.eigenvalues k : ℂ) * star (U r k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [(heig01 k).resolve_right (Finset.mem_filter.mp hk).2]; simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]; simp
  -- Reshape U|_{I1} into square matrix V : Matrix σ (Fin q × {k // k ∈ I1}) ℂ via bijection eσ!
  have hcard_eq : Fintype.card σ = Fintype.card (Fin q × {k // k ∈ I1}) := by
    rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hI1_card]
  let eσ : σ ≃ (Fin q × {k // k ∈ I1}) := Fintype.equivOfCardEq hcard_eq
  let V : Matrix σ σ ℂ := Matrix.of fun x y =>
    ((Real.sqrt q : ℝ) : ℂ) * U ((eσ y).1, x) (eσ y).2.1
  have hsqrt2 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    have h : (Real.sqrt q : ℝ) * (Real.sqrt q : ℝ) = (q : ℝ) := Real.mul_self_sqrt (by positivity)
    exact_mod_cast h
  have hstar_sqrt : star (((Real.sqrt q : ℝ) : ℂ)) = ((Real.sqrt q : ℝ) : ℂ) := by
    simp [Complex.star_def]
  -- V * Vᴴ = 1 from hflat!
  have hVVh : V * Vᴴ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply,
      star_mul', hstar_sqrt]
    rw [Equiv.sum_comp eσ (fun p : Fin q × {k // k ∈ I1} =>
      ((Real.sqrt q : ℝ) : ℂ) * U (p.1, x) p.2.1 * (((Real.sqrt q : ℝ) : ℂ) * star (U (p.1, y) p.2.1)))]
    rw [Fintype.sum_prod_type]
    have hpull : ∑ a : Fin q, ∑ k : {k // k ∈ I1},
        ((Real.sqrt q : ℝ) : ℂ) * U (a, x) k.1 * (((Real.sqrt q : ℝ) : ℂ) * star (U (a, y) k.1)) =
        (q : ℂ) * ∑ a : Fin q, ∑ k ∈ I1, U (a, x) k * star (U (a, y) k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_attach I1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc ((Real.sqrt q : ℝ) : ℂ) * U (a, x) k.1 * (((Real.sqrt q : ℝ) : ℂ) * star (U (a, y) k.1))
          = (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ)) * (U (a, x) k.1 * star (U (a, y) k.1)) := by ring
        _ = (q : ℂ) * (U (a, x) k.1 * star (U (a, y) k.1)) := by rw [hsqrt2]
    rw [hpull]
    have hsumP : ∑ a : Fin q, ∑ k ∈ I1, U (a, x) k * star (U (a, y) k) = ∑ a : Fin q, P' (a, x) (a, y) :=
      Finset.sum_congr rfl fun a _ => (hP'_entry (a, x) (a, y)).symm
    rw [hsumP, hflat x y]
    split_ifs <;> simp [hq0]
  -- Hence Vᴴ * V = 1 by mat_mul_eq_one_comm!
  have hVhV : Vᴴ * V = 1 := mat_mul_eq_one_comm hVVh
  -- Extract orthogonality: ∑ x : σ, star (U (a₁, x) k₁) * U (a₂, x) k₂ = q⁻¹ δ_{a₁,a₂} δ_{k₁,k₂}!
  have horth : ∀ (a₁ a₂ : Fin q) (k₁ k₂ : Fin q × σ), k₁ ∈ I1 → k₂ ∈ I1 →
      ∑ x : σ, star (U (a₁, x) k₁) * U (a₂, x) k₂ =
      if a₁ = a₂ ∧ k₁ = k₂ then (q : ℂ)⁻¹ else 0 := by
    intro a₁ a₂ k₁ k₂ hk₁ hk₂
    have h1 := congr_fun (congr_fun hVhV (eσ.symm (a₁, ⟨k₁, hk₁⟩))) (eσ.symm (a₂, ⟨k₂, hk₂⟩))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
      Equiv.apply_symm_apply, Matrix.one_apply, star_mul', hstar_sqrt] at h1
    have hpull : ∑ x : σ, ((Real.sqrt q : ℝ) : ℂ) * star (U (a₁, x) k₁) *
        (((Real.sqrt q : ℝ) : ℂ) * U (a₂, x) k₂) =
        (q : ℂ) * ∑ x : σ, star (U (a₁, x) k₁) * U (a₂, x) k₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      calc ((Real.sqrt q : ℝ) : ℂ) * star (U (a₁, x) k₁) * (((Real.sqrt q : ℝ) : ℂ) * U (a₂, x) k₂)
          = (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ)) * (star (U (a₁, x) k₁) * U (a₂, x) k₂) := by ring
        _ = (q : ℂ) * (star (U (a₁, x) k₁) * U (a₂, x) k₂) := by rw [hsqrt2]
    rw [hpull] at h1
    have heq_iff : (eσ.symm (a₁, ⟨k₁, hk₁⟩) = eσ.symm (a₂, ⟨k₂, hk₂⟩)) ↔ (a₁ = a₂ ∧ k₁ = k₂) := by
      constructor
      · intro h; have := eσ.symm.injective h
        exact ⟨congr_arg Prod.fst this, congr_arg Subtype.val (congr_arg Prod.snd this)⟩
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [heq_iff] at h1
    have hmul := congr_arg ((q : ℂ)⁻¹ * ·) h1
    rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul] at hmul
    rw [hmul]; split_ifs <;> simp
  -- Finally evaluate ∑ x y, P' (a, x) (b, y) * P' (d, y) (c, x)!
  simp_rw [hP'_entry]
  have hrearr : ∑ x : σ, ∑ y : σ,
      (∑ k ∈ I1, U (a, x) k * star (U (b, y) k)) * (∑ l ∈ I1, U (d, y) l * star (U (c, x) l)) =
      ∑ k ∈ I1, ∑ l ∈ I1,
        (∑ x : σ, star (U (c, x) l) * U (a, x) k) * (∑ y : σ, star (U (b, y) k) * U (d, y) l) := by
    have hinner : ∀ x y : σ,
        (∑ k ∈ I1, U (a, x) k * star (U (b, y) k)) * (∑ l ∈ I1, U (d, y) l * star (U (c, x) l)) =
        ∑ k ∈ I1, ∑ l ∈ I1, (star (U (c, x) l) * U (a, x) k) * (star (U (b, y) k) * U (d, y) l) := by
      intro x y
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hinner]
    trans ∑ x : σ, ∑ k ∈ I1, ∑ l ∈ I1, ∑ y : σ,
        (star (U (c, x) l) * U (a, x) k) * (star (U (b, y) k) * U (d, y) l)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  rw [hrearr]
  have hterm : ∑ k ∈ I1, ∑ l ∈ I1,
      (∑ x : σ, star (U (c, x) l) * U (a, x) k) * (∑ y : σ, star (U (b, y) k) * U (d, y) l) =
      ∑ k ∈ I1, if a = c ∧ b = d then ((q : ℂ) ^ 2)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single k]
    · rw [horth c a k k hk hk, horth b d k k hk hk]
      by_cases hac : a = c <;> by_cases hbd : b = d <;>
        simp [hac, hbd, eq_comm, sq]
    · intro l hl hlk
      rw [horth c a l k hl hk, if_neg (fun h => hlk h.2), zero_mul]
    · intro h; exact absurd hk h
  rw [hterm, Finset.sum_const, nsmul_eq_mul, hI1_card]
  split_ifs <;> simp [div_eq_mul_inv]

/-- Subset Gram matrix `G^{(S)}_{αβ}` of Theorem 2(c) (Eq. (16)):
`G^{(S)}_{αβ} := (q² / K²) ∑_{supp(γ) = S} Tr((H_α ⊗ E_γ) P) * conj(Tr((H_β ⊗ E_γ) P))`. -/
noncomputable def subsetGram {n q : ℕ} (B : UnitaryErrorBasis q) (K : ℕ)
    (i : Fin (n + 1)) (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (P : Op (n + 1) q) (H : Fin (q * q - 1) → Matrix (Fin q) (Fin q) ℂ)
    (S : Finset (Fin n)) (α β : Fin (q * q - 1)) : ℂ :=
  ((q : ℂ) ^ 2 / (K : ℂ) ^ 2) *
    ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ = S),
      (siteLiftOp i e (H α) (tensorOp B γ) * P).trace *
        star (siteLiftOp i e (H β) (tensorOp B γ) * P).trace

/-- Total weight-`m_C` Gram matrix `G^{(m_C)}_{αβ} := ∑_{|S| = m_C} G^{(S)}_{αβ}` (Eq. (16)). -/
noncomputable def totalGram {n q : ℕ} (B : UnitaryErrorBasis q) (K : ℕ)
    (i : Fin (n + 1)) (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (P : Op (n + 1) q) (H : Fin (q * q - 1) → Matrix (Fin q) (Fin q) ℂ)
    (mC : ℕ) (α β : Fin (q * q - 1)) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard mC, subsetGram B K i e P H S α β

set_option maxHeartbeats 1200000 in
/-- **Theorem 2(c) (`thm:shadow`, Eq. (16) — Universal One-Site Rigidity & All-`q` `su(q)`-Isotropy)**:
For any `((n + 1, K, d))_q` QMDS code `P` (`d ≥ 2`, `m_C = n + 1 - d + 1`), every site
`i : Fin (n + 1)`, every unit vector `|v⟩ ∈ S(ℂ^q)`, and every Hilbert–Schmidt orthonormal basis
`{H_α}_{α=1}^{q² - 1}` of traceless Hermitian `q × q` matrices:
1. `P_v = q ⟨v|_i P |v⟩_i` is a rank-`K` Hermitian projector with `B_0(P_v) = 1`,
   `B_1(P_v) = ... = B_{d - 2}(P_v) = 0`, `A_0(P_v) = 1`, `A_1(P_v) = ... = A_{m_C - 1}(P_v) = 0`,
   and `A_{m_C}(P_v) = (q - 1) C(n, m_C)`.
2. Every `A_j(P_v)` (`0 ≤ j ≤ n`) is uniquely determined by `(n, q, d)` independently of `i` and `|v⟩`.
3. For every `m_C`-subset `S ⊆ Fin n`, `G^{(S)} = q I_{q² - 1}`, and hence
   `G^{(m_C)} = q C(n, m_C) I_{q² - 1} = (q / (q - 1)) A_{m_C}(P_v) I_{q² - 1}`. -/
theorem one_site_rigidity_and_isotropy {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op (n + 1) q}
    (hP : IsQMDSCode (n + 1) q d B P) (hd : 2 ≤ d)
    (i : Fin (n + 1)) (e : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i} : Finset _)ᶜ})
    (v : Fin q → ℂ) (hv : ∑ a : Fin q, normSqC (v a) = 1)
    (H : Fin (q * q - 1) → Matrix (Fin q) (Fin q) ℂ)
    (hH_tr : ∀ α, (H α).trace = 0)
    (hH_ortho : ∀ α β, ((H α)ᴴ * H β).trace = if α = β then 1 else 0) :
    let K := qmdsK (n + 1) q d
    let mC := qmdsMc (n + 1) d
    let Pv := oneSiteProj i e v P
    -- (1) Projector & purity properties of P_v:
    Pvᴴ = Pv ∧ Pv * Pv = Pv ∧ Pv.trace = (K : ℂ) ∧
    SL_B B K Pv 0 = 1 ∧ (∀ j, 1 ≤ j → j ≤ d - 2 → SL_B B K Pv j = 0) ∧
    SL_A B K Pv 0 = 1 ∧ (∀ j, 1 ≤ j → j ≤ mC - 1 → SL_A B K Pv j = 0) ∧
    SL_A B K Pv mC = ((q : ℝ) - 1) * (n.choose mC : ℝ) ∧
    -- (2) Site- and vector-independence of all A_j(P_v):
    (∀ (i' : Fin (n + 1)) (e' : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i'} : Finset _)ᶜ})
       (v' : Fin q → ℂ), (∑ a : Fin q, normSqC (v' a) = 1) →
       ∀ j, j ≤ n → SL_A B K (oneSiteProj i' e' v' P) j = SL_A B K Pv j) ∧
    -- (3) Universal all-q su(q)-isotropy G^{(S)} = q I and G^{(m_C)} = q C(n, m_C) I:
    (∀ S : Finset (Fin n), S.card = mC → ∀ α β,
      subsetGram B K i e P H S α β = if α = β then (q : ℂ) else 0) ∧
    (∀ α β, totalGram B K i e P H mC α β =
      if α = β then (q : ℂ) * (n.choose mC : ℂ) else 0) := by
  intro K mC Pv
  have hKpos : 0 < K := qmdsK_pos B.hq
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hK0C : (K : ℂ) ≠ 0 := by exact_mod_cast hK0
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  have hq0C : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hmc_le_n : mC ≤ n := by dsimp [mC, qmdsMc]; have := hP.hn; omega
  -- Helper: prove all basic projector & enumerator facts for ANY (i', e', v') with ∑ |v'|² = 1!
  have hbasic : ∀ (i' : Fin (n + 1)) (e' : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i'} : Finset _)ᶜ})
      (v' : Fin q → ℂ), (∑ a : Fin q, normSqC (v' a) = 1) →
      let Qv := oneSiteProj i' e' v' P
      Qvᴴ = Qv ∧ Qv * Qv = Qv ∧ Qv.trace = (K : ℂ) ∧
      SL_B B K Qv 0 = 1 ∧ (∀ j, 1 ≤ j → j ≤ d - 2 → SL_B B K Qv j = 0) ∧
      SL_A B K Qv 0 = 1 ∧ (∀ j, 1 ≤ j → j ≤ mC - 1 → SL_A B K Qv j = 0) ∧
      SL_A B K Qv mC = ((q : ℝ) - 1) * (n.choose mC : ℝ) := by
    intro i' e' v' hv' Qv
    have hv'C : ∑ a : Fin q, v' a * star (v' a) = 1 := by
      apply Complex.ext
      · rw [complex_re_sum, Complex.one_re]; exact hv'
      · simp only [Complex.one_im]
        have him : (∑ a : Fin q, v' a * star (v' a)).im = ∑ a : Fin q, (v' a * star (v' a)).im := by
          clear hv'; induction (Finset.univ : Finset (Fin q)) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => simp [ih]
        rw [him]; refine Finset.sum_eq_zero fun a _ => ?_
        simp [Complex.mul_im, Complex.star_def, mul_comm]
    have htr_r1 : (rankOne v').trace = 1 := by
      simpa [Matrix.trace, Matrix.diag, rankOne] using hv'C
    -- Key KL identity on P: P * siteLiftOp i' e' (rankOne v') 1 * P = q⁻¹ • P!
    have hP_r1_P : P * siteLiftOp i' e' (rankOne v') 1 * P = (q : ℂ)⁻¹ • P := by
      rw [ueb_expand_single B (rankOne v'), siteLiftOp_sum_left, Finset.mul_sum, Finset.sum_mul]
      let a0 : Fin (q * q) := ⟨0, by nlinarith [B.hq]⟩
      rw [Finset.sum_eq_single a0]
      · rw [siteLiftOp_smul_left, B.U_zero, Matrix.conjTranspose_one, Matrix.one_mul, htr_r1, mul_one]
        have h1 : siteLiftOp i' e' 1 (1 : Op n q) = 1 := by
          ext x y; simp only [siteLiftOp, Matrix.of_apply, Matrix.one_apply]
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [if_neg hxy]
            by_cases hxi : x i' = y i'
            · rw [if_pos hxi, one_mul, if_neg]
              intro hfun; apply hxy; funext k
              by_cases hk : k = i'
              · subst hk; exact hxi
              · have hk' : k ∈ ({i'} : Finset (Fin (n + 1)))ᶜ := by simp [hk]
                have := congr_fun hfun (e'.symm ⟨k, hk'⟩); simpa using this
            · rw [if_neg hxi, zero_mul]
        rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.idem]
      · intro a _ ha
        rw [siteLiftOp_smul_left, Matrix.mul_smul, Matrix.smul_mul]
        have h1 : siteLiftOp i' e' (B.U a) (1 : Op n q) =
            tensorOp B (insertBasisIdx i' e' a (fun _ => a0)) := by
          rw [← tensorOp_zero B, siteLiftOp_tensorOp]
        have hwt : opWt (insertBasisIdx i' e' a (fun _ => a0)) = 1 := by
          rw [opWt_insertBasisIdx]
          have hwt0 : opWt (fun (_ : Fin n) => a0) = 0 := by simp [opWt, opSupp, a0]
          have ha0 : a.1 ≠ 0 := fun h => ha (Fin.ext h)
          simp [hwt0, ha0]
        rw [h1, qmds_P_mul_E_mul_P_zero hP _ (by omega) (by omega), smul_zero]
      · intro h; exact absurd (Finset.mem_univ a0) h
    -- Same for any E_γ of weight 1 ≤ opWt γ ≤ d - 2: P * (|v'⟩⟨v'|_{i'} ⊗ E_γ) * P = 0!
    have hP_r1E_P : ∀ γ : BasisIdx n q, 1 ≤ opWt γ → opWt γ ≤ d - 2 →
        P * siteLiftOp i' e' (rankOne v') (tensorOp B γ) * P = 0 := by
      intro γ h1 h2
      rw [ueb_expand_single B (rankOne v'), siteLiftOp_sum_left, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [siteLiftOp_smul_left, Matrix.mul_smul, Matrix.smul_mul, siteLiftOp_tensorOp]
      have hwt := opWt_insertBasisIdx i' e' a γ
      rw [qmds_P_mul_E_mul_P_zero hP _ (by omega) (by split_ifs at hwt <;> omega), smul_zero]
    -- Trace vanishing for 1 ≤ opWt γ ≤ mC - 1: Tr((|v'⟩⟨v'|_{i'} ⊗ E_γ) * P) = 0!
    have htr_r1E_P : ∀ γ : BasisIdx n q, 1 ≤ opWt γ → opWt γ ≤ mC - 1 →
        (siteLiftOp i' e' (rankOne v') (tensorOp B γ) * P).trace = 0 := by
      intro γ h1 h2
      rw [ueb_expand_single B (rankOne v'), siteLiftOp_sum_left, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [siteLiftOp_smul_left, Matrix.smul_mul, Matrix.trace_smul, siteLiftOp_tensorOp]
      have hwt := opWt_insertBasisIdx i' e' a γ
      rw [qmds_trace_E_mul_P_zero hP _ (by omega) (by split_ifs at hwt <;> omega), smul_zero]
    -- (1a) Hermiticity of Qv
    have hQvH : Qvᴴ = Qv := by
      ext x y
      have hstar_q : star (q : ℂ) = (q : ℂ) := by simp
      simp only [Matrix.conjTranspose_apply, Qv, oneSiteProj, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, star_mul', hstar_q, star_sum, star_star]
      refine congr_arg ((q : ℂ) * ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hPh := congr_fun (congr_fun hP.herm
        (glueConfig {i'} (fun _ => a) (fun k => x (e'.symm k))))
        (glueConfig {i'} (fun _ => b) (fun k => y (e'.symm k)))
      simp only [Matrix.conjTranspose_apply] at hPh
      rw [hPh]; ring
    -- (1b) Idempotence of Qv from hP_r1_P!
    have hQvI : Qv * Qv = Qv := by
      let eCfg : (Fin q × QConfig n q) ≃ QConfig (n + 1) q :=
        { toFun := fun p => glueConfig {i'} (fun _ => p.1) (fun k => p.2 (e'.symm k))
          invFun := fun x => (x i', fun k => x (e' k).1)
          left_inv := fun ⟨a, x⟩ => Prod.ext (by simp [glueConfig])
            (funext fun k => by
              have hne : (e' k).1 ≠ i' := by have := Finset.mem_compl.mp (e' k).2; simpa using this
              simp [glueConfig, hne])
          right_inv := fun x => funext fun k => by
            by_cases hk : k = i'
            · subst hk; simp [glueConfig]
            · simp [glueConfig, hk] }
      ext x y
      simp only [Matrix.mul_apply, Qv, oneSiteProj, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      -- Compute ⟨v', x| P (|v'⟩⟨v'| ⊗ I) P |v', y⟩ directly from hP_r1_P!
      have hmat : ∀ a d : Fin q,
          ∑ b : Fin q, ∑ c : Fin q, ∑ z : QConfig n q,
            v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z)) * P (eCfg (c, z)) (eCfg (d, y)) =
          (q : ℂ)⁻¹ * P (eCfg (a, x)) (eCfg (d, y)) := by
        intro a d
        have h1 := congr_fun (congr_fun hP_r1_P (eCfg (a, x))) (eCfg (d, y))
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1
        rw [← Equiv.sum_comp eCfg] at h1
        simp_rw [← Equiv.sum_comp eCfg, Fintype.sum_prod_type] at h1
        rw [← h1]
        -- Collapse siteLiftOp i' e' (rankOne v') 1 (eCfg (b, z₁)) (eCfg (c, z₂)) = v' b * star (v' c) * δ_{z₁, z₂}
        trans ∑ c : Fin q, ∑ z₂ : QConfig n q, ∑ b : Fin q, ∑ z₁ : QConfig n q,
            P (eCfg (a, x)) (eCfg (b, z₁)) *
              (v' b * star (v' c) * if z₁ = z₂ then 1 else 0) * P (eCfg (c, z₂)) (eCfg (d, y))
        · symm
          trans ∑ c : Fin q, ∑ b : Fin q, ∑ z₂ : QConfig n q,
              v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z₂)) * P (eCfg (c, z₂)) (eCfg (d, y))
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z₂ _ => ?_
            rw [Finset.sum_eq_single z₂]
            · simp only [↓reduceIte, mul_one]; ring
            · intro z₁ _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ z₂) h
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          have hSL : siteLiftOp i' e' (rankOne v') (1 : Op n q) (eCfg (b, z₁)) (eCfg (c, z₂)) =
              v' b * star (v' c) * if z₁ = z₂ then 1 else 0 := by
            have h1' : eCfg (b, z₁) i' = b := by simp [eCfg, glueConfig]
            have h2' : eCfg (c, z₂) i' = c := by simp [eCfg, glueConfig]
            have h3' : (fun k => eCfg (b, z₁) (e' k).1) = z₁ := by
              funext k; have hne : (e' k).1 ≠ i' := by have := Finset.mem_compl.mp (e' k).2; simpa using this
              simp [eCfg, glueConfig, hne]
            have h4' : (fun k => eCfg (c, z₂) (e' k).1) = z₂ := by
              funext k; have hne : (e' k).1 ≠ i' := by have := Finset.mem_compl.mp (e' k).2; simpa using this
              simp [eCfg, glueConfig, hne]
            simp [siteLiftOp, rankOne, Matrix.one_apply, h1', h2', h3', h4']
          rw [hSL]
      change ∑ z : QConfig n q,
          ((q : ℂ) * ∑ a : Fin q, ∑ b : Fin q, star (v' a) * v' b * P (eCfg (a, x)) (eCfg (b, z))) *
          ((q : ℂ) * ∑ c : Fin q, ∑ d : Fin q, star (v' c) * v' d * P (eCfg (c, z)) (eCfg (d, y))) =
          (q : ℂ) * ∑ a : Fin q, ∑ d : Fin q, star (v' a) * v' d * P (eCfg (a, x)) (eCfg (d, y))
      calc ∑ z : QConfig n q,
            ((q : ℂ) * ∑ a : Fin q, ∑ b : Fin q, star (v' a) * v' b * P (eCfg (a, x)) (eCfg (b, z))) *
            ((q : ℂ) * ∑ c : Fin q, ∑ d : Fin q, star (v' c) * v' d * P (eCfg (c, z)) (eCfg (d, y)))
          = ((q : ℂ) * (q : ℂ)) * ∑ a : Fin q, ∑ d : Fin q, star (v' a) * v' d *
              ∑ b : Fin q, ∑ c : Fin q, ∑ z : QConfig n q,
                v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z)) * P (eCfg (c, z)) (eCfg (d, y)) := by
            trans ∑ z : QConfig n q, ((q : ℂ) * (q : ℂ)) *
                ∑ a : Fin q, ∑ d : Fin q, ∑ b : Fin q, ∑ c : Fin q,
                  star (v' a) * v' d * (v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z)) * P (eCfg (c, z)) (eCfg (d, y)))
            · refine Finset.sum_congr rfl fun z _ => ?_
              calc ((q : ℂ) * ∑ a : Fin q, ∑ b : Fin q, star (v' a) * v' b * P (eCfg (a, x)) (eCfg (b, z))) *
                    ((q : ℂ) * ∑ c : Fin q, ∑ d : Fin q, star (v' c) * v' d * P (eCfg (c, z)) (eCfg (d, y)))
                  = ((q : ℂ) * (q : ℂ)) *
                    ((∑ a : Fin q, ∑ b : Fin q, star (v' a) * v' b * P (eCfg (a, x)) (eCfg (b, z))) *
                     (∑ c : Fin q, ∑ d : Fin q, star (v' c) * v' d * P (eCfg (c, z)) (eCfg (d, y)))) := by ring
                _ = _ := by
                  congr 1
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                  trans ∑ b : Fin q, ∑ d : Fin q, ∑ c : Fin q,
                      star (v' a) * v' d * (v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z)) * P (eCfg (c, z)) (eCfg (d, y)))
                  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.mul_sum, Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
                  · exact Finset.sum_comm
            · rw [← Finset.mul_sum]; congr 1
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
        _ = ((q : ℂ) * (q : ℂ)) * ∑ a : Fin q, ∑ d : Fin q, star (v' a) * v' d *
              ((q : ℂ)⁻¹ * P (eCfg (a, x)) (eCfg (d, y))) := by
            congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by rw [hmat a d]
        _ = (q : ℂ) * ∑ a : Fin q, ∑ d : Fin q, star (v' a) * v' d * P (eCfg (a, x)) (eCfg (d, y)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by field_simp [hq0C]
    -- (1c) Trace of Qv = K from trace_mul_oneSiteProj + hP_r1_P!
    have hQvTr : Qv.trace = (K : ℂ) := by
      have h1 := trace_mul_oneSiteProj i' e' v' P 1
      rw [Matrix.one_mul] at h1
      have h2 : (siteLiftOp i' e' (rankOne v') 1 * P).trace = (q : ℂ)⁻¹ * (K : ℂ) := by
        calc (siteLiftOp i' e' (rankOne v') 1 * P).trace
            = (siteLiftOp i' e' (rankOne v') 1 * (P * P)).trace := by rw [hP.idem]
          _ = (P * siteLiftOp i' e' (rankOne v') 1 * P).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = ((q : ℂ)⁻¹ • P).trace := by rw [hP_r1_P]
          _ = (q : ℂ)⁻¹ * (K : ℂ) := by rw [Matrix.trace_smul, hP.trace_eq]; rfl
      rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ hq0C, one_mul]
    -- (1d) SL_B 0 = 1 and SL_A 0 = 1
    have hB0 : SL_B B K Qv 0 = 1 := by
      simp only [SL_B]
      let γ0 : BasisIdx n q := fun _ => ⟨0, by nlinarith [B.hq]⟩
      have hfilt : Finset.univ.filter (fun γ : BasisIdx n q => opWt γ = 0) = {γ0} := by
        ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          opWt, Finset.card_eq_zero]
        constructor
        · intro hemp; ext k
          have : k ∉ opSupp γ := hemp ▸ Finset.notMem_empty k
          simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
          exact this
        · rintro rfl; simp [opSupp, γ0]
      rw [hfilt, Finset.sum_singleton, tensorOp_zero, Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.mul_one, hQvI, hQvTr, Complex.natCast_re, inv_mul_cancel₀ hK0]
    have hA0 : SL_A B K Qv 0 = 1 := by
      simp only [SL_A]
      let γ0 : BasisIdx n q := fun _ => ⟨0, by nlinarith [B.hq]⟩
      have hfilt : Finset.univ.filter (fun γ : BasisIdx n q => opWt γ = 0) = {γ0} := by
        ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          opWt, Finset.card_eq_zero]
        constructor
        · intro hemp; ext k
          have : k ∉ opSupp γ := hemp ▸ Finset.notMem_empty k
          simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
          exact this
        · rintro rfl; simp [opSupp, γ0]
      rw [hfilt, Finset.sum_singleton, tensorOp_zero, Matrix.one_mul, hQvTr]
      have hns : normSqC (K : ℂ) = (K : ℝ) ^ 2 := by
        simp [normSqC, Complex.star_def, sq]
      rw [hns, inv_mul_cancel₀ (pow_ne_zero 2 hK0)]
    -- (1e) SL_B j = 0 for 1 ≤ j ≤ d - 2 (since Qv * E_γ * Qv = 0 from hP_r1E_P!)
    have hBj0 : ∀ j, 1 ≤ j → j ≤ d - 2 → SL_B B K Qv j = 0 := by
      intro j hj1 hj2
      simp only [SL_B]
      suffices hsum : ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opWt γ = j),
          (tensorOp B γ * Qv * (tensorOp B γ)ᴴ * Qv).trace.re = 0 by rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hwt : opWt γ = j := (Finset.mem_filter.mp hγ).2
      -- Show Qv * E_γ * Qv = 0 directly from hP_r1E_P!
      have hQvEQv : Qv * tensorOp B γ * Qv = 0 := by
        let eCfg : (Fin q × QConfig n q) ≃ QConfig (n + 1) q :=
          { toFun := fun p => glueConfig {i'} (fun _ => p.1) (fun k => p.2 (e'.symm k))
            invFun := fun x => (x i', fun k => x (e' k).1)
            left_inv := fun ⟨a, x⟩ => Prod.ext (by simp [glueConfig])
              (funext fun k => by
                have hne : (e' k).1 ≠ i' := by have := Finset.mem_compl.mp (e' k).2; simpa using this
                simp [glueConfig, hne])
            right_inv := fun x => funext fun k => by
              by_cases hk : k = i'
              · subst hk; simp [glueConfig]
              · simp [glueConfig, hk] }
        have hzero := hP_r1E_P γ (by omega) (by omega)
        ext x y
        simp only [Matrix.mul_apply, Qv, oneSiteProj, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, Matrix.zero_apply]
        have hinner : ∀ a d_idx : Fin q,
            ∑ z₁ : QConfig n q, ∑ z₂ : QConfig n q, ∑ b : Fin q, ∑ c : Fin q,
              v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z₁)) *
                tensorOp B γ z₁ z₂ * P (eCfg (c, z₂)) (eCfg (d_idx, y)) = 0 := by
          intro a d_idx
          have h1 := congr_fun (congr_fun hzero (eCfg (a, x))) (eCfg (d_idx, y))
          simp only [Matrix.mul_apply, Matrix.zero_apply] at h1
          rw [← Equiv.sum_comp eCfg] at h1
          simp_rw [← Equiv.sum_comp eCfg, Fintype.sum_prod_type] at h1
          rw [← h1]
          trans ∑ c : Fin q, ∑ z₂ : QConfig n q, ∑ b : Fin q, ∑ z₁ : QConfig n q,
              P (eCfg (a, x)) (eCfg (b, z₁)) *
                siteLiftOp i' e' (rankOne v') (tensorOp B γ) (eCfg (b, z₁)) (eCfg (c, z₂)) *
                P (eCfg (c, z₂)) (eCfg (d_idx, y))
          · -- reorder sums (z₁, z₂, b, c) ↔ (c, z₂, b, z₁)
            have hSL : ∀ b c z₁ z₂,
                siteLiftOp i' e' (rankOne v') (tensorOp B γ) (eCfg (b, z₁)) (eCfg (c, z₂)) =
                v' b * star (v' c) * tensorOp B γ z₁ z₂ := by
              intro b c z₁ z₂
              have h1' : eCfg (b, z₁) i' = b := by simp [eCfg, glueConfig]
              have h2' : eCfg (c, z₂) i' = c := by simp [eCfg, glueConfig]
              have h3' : (fun k => eCfg (b, z₁) (e' k).1) = z₁ := by
                funext k; have hne : (e' k).1 ≠ i' := by have := Finset.mem_compl.mp (e' k).2; simpa using this
                simp [eCfg, glueConfig, hne]
              have h4' : (fun k => eCfg (c, z₂) (e' k).1) = z₂ := by
                funext k; have hne : (e' k).1 ≠ i' := by have := Finset.mem_compl.mp (e' k).2; simpa using this
                simp [eCfg, glueConfig, hne]
              simp [siteLiftOp, rankOne, h1', h2', h3', h4']
            simp_rw [hSL]
            rw [Finset.sum_comm]
            trans ∑ z₂ : QConfig n q, ∑ c : Fin q, ∑ b : Fin q, ∑ z₁ : QConfig n q,
                P (eCfg (a, x)) (eCfg (b, z₁)) * (v' b * star (v' c) * tensorOp B γ z₁ z₂) *
                  P (eCfg (c, z₂)) (eCfg (d_idx, y))
            · refine Finset.sum_congr rfl fun z₂ _ => ?_
              rw [Finset.sum_comm]
              trans ∑ b : Fin q, ∑ c : Fin q, ∑ z₁ : QConfig n q,
                  P (eCfg (a, x)) (eCfg (b, z₁)) * (v' b * star (v' c) * tensorOp B γ z₁ z₂) *
                    P (eCfg (c, z₂)) (eCfg (d_idx, y))
              · refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z₁ _ => by ring
              · exact Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z₂ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
        -- Factor out q^2 and ∑ a d, star (v' a) * v' d * hinner a d!
        have hLHS : ∑ z₂ : QConfig n q,
            (∑ z₁ : QConfig n q,
              ((q : ℂ) * ∑ a : Fin q, ∑ b : Fin q, star (v' a) * v' b * P (eCfg (a, x)) (eCfg (b, z₁))) *
              tensorOp B γ z₁ z₂) *
            ((q : ℂ) * ∑ c : Fin q, ∑ d_idx : Fin q, star (v' c) * v' d_idx * P (eCfg (c, z₂)) (eCfg (d_idx, y))) =
            ((q : ℂ) * (q : ℂ)) * ∑ a : Fin q, ∑ d_idx : Fin q, star (v' a) * v' d_idx *
              ∑ z₁ : QConfig n q, ∑ z₂ : QConfig n q, ∑ b : Fin q, ∑ c : Fin q,
                v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z₁)) *
                  tensorOp B γ z₁ z₂ * P (eCfg (c, z₂)) (eCfg (d_idx, y)) := by
          trans ∑ z₂ : QConfig n q, ∑ z₁ : QConfig n q, ((q : ℂ) * (q : ℂ)) *
              ∑ a : Fin q, ∑ d_idx : Fin q, ∑ b : Fin q, ∑ c : Fin q,
                star (v' a) * v' d_idx *
                  (v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z₁)) *
                    tensorOp B γ z₁ z₂ * P (eCfg (c, z₂)) (eCfg (d_idx, y)))
          · refine Finset.sum_congr rfl fun z₂ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z₁ _ => ?_
            calc ((q : ℂ) * ∑ a : Fin q, ∑ b : Fin q, star (v' a) * v' b * P (eCfg (a, x)) (eCfg (b, z₁))) *
                  tensorOp B γ z₁ z₂ *
                  ((q : ℂ) * ∑ c : Fin q, ∑ d_idx : Fin q, star (v' c) * v' d_idx * P (eCfg (c, z₂)) (eCfg (d_idx, y)))
                = ((q : ℂ) * (q : ℂ)) * (tensorOp B γ z₁ z₂ *
                    ((∑ a : Fin q, ∑ b : Fin q, star (v' a) * v' b * P (eCfg (a, x)) (eCfg (b, z₁))) *
                     (∑ c : Fin q, ∑ d_idx : Fin q, star (v' c) * v' d_idx * P (eCfg (c, z₂)) (eCfg (d_idx, y))))) := by ring
              _ = _ := by
                congr 1; rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                trans ∑ b : Fin q, ∑ d_idx : Fin q, ∑ c : Fin q,
                    star (v' a) * v' d_idx *
                      (v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z₁)) *
                        tensorOp B γ z₁ z₂ * P (eCfg (c, z₂)) (eCfg (d_idx, y)))
                · rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun d_idx _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun c _ => by ring
                · exact Finset.sum_comm
          · rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
            refine congr_arg (((q : ℂ) * (q : ℂ)) * ·) ?_
            trans ∑ z₁ : QConfig n q, ∑ a : Fin q, ∑ d_idx : Fin q, ∑ z₂ : QConfig n q,
                ∑ b : Fin q, ∑ c : Fin q,
                  star (v' a) * v' d_idx *
                    (v' b * star (v' c) * P (eCfg (a, x)) (eCfg (b, z₁)) *
                      tensorOp B γ z₁ z₂ * P (eCfg (c, z₂)) (eCfg (d_idx, y)))
            · refine Finset.sum_congr rfl fun z₁ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d_idx _ => Finset.sum_congr rfl fun z₂ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d_idx _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₁ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₂ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
        change ∑ z₂ : QConfig n q,
            (∑ z₁ : QConfig n q,
              ((q : ℂ) * ∑ a : Fin q, ∑ b : Fin q, star (v' a) * v' b * P (eCfg (a, x)) (eCfg (b, z₁))) *
              tensorOp B γ z₁ z₂) *
            ((q : ℂ) * ∑ c : Fin q, ∑ d_idx : Fin q, star (v' c) * v' d_idx * P (eCfg (c, z₂)) (eCfg (d_idx, y))) = 0
        rw [hLHS]; simp_rw [hinner, mul_zero, Finset.sum_const_zero, mul_zero]
      rw [trace_EPEhP_eq_normSq hQvH hQvI, hQvEQv, Matrix.conjTranspose_zero, Matrix.zero_mul,
          Matrix.trace_zero, Complex.zero_re]
    -- (1f) SL_A j = 0 for 1 ≤ j ≤ mC - 1 from trace_mul_oneSiteProj + htr_r1E_P!
    have hAj0 : ∀ j, 1 ≤ j → j ≤ mC - 1 → SL_A B K Qv j = 0 := by
      intro j hj1 hj2
      simp only [SL_A]
      suffices hsum : ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opWt γ = j),
          normSqC (tensorOp B γ * Qv).trace = 0 by rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hwt : opWt γ = j := (Finset.mem_filter.mp hγ).2
      rw [trace_mul_oneSiteProj, htr_r1E_P γ (by omega) (by omega), mul_zero, normSqC_eq_zero_iff]
    -- (1g) SL_A mC = (q - 1) * C(n, mC) from quantum_macwilliams at s = mC!
    have hAmC : SL_A B K Qv mC = ((q : ℝ) - 1) * (n.choose mC : ℝ) := by
      have hmw := quantum_macwilliams B K hKpos Qv hQvH mC hmc_le_n
      have hns : n - mC = d - 2 := by dsimp [mC, qmdsMc]; have := hP.hn; omega
      have hLHS_mw : ∑ j ∈ Finset.range (n - mC + 1), ((n - j).choose mC : ℝ) * SL_B B K Qv j =
          (n.choose mC : ℝ) := by
        rw [Finset.sum_eq_single 0]
        · simp [hB0]
        · intro j hj hj0; rw [Finset.mem_range] at hj
          rw [hBj0 j (by omega) (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have hRHS_mw : ∑ j ∈ Finset.range (mC + 1), ((n - j).choose (n - mC) : ℝ) * SL_A B K Qv j =
          (n.choose mC : ℝ) + SL_A B K Qv mC := by
        rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, Nat.choose_symm hmc_le_n, hA0, Nat.choose_self]; simp
        · intro j hj hj0; rw [Finset.mem_range] at hj
          rw [hAj0 j (by omega) (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by dsimp [mC, qmdsMc]; have := hP.hn; omega)) h
      have hfac : (K : ℝ) * (q : ℝ) ^ (n : ℤ) / (q : ℝ) ^ (2 * mC) = (q : ℝ)⁻¹ := by
        simp only [K, qmdsK, mC, qmdsMc, zpow_natCast, Nat.cast_pow]
        rw [← pow_add]
        have hexp : 2 * (n + 1 - d + 1) = (n + 1 + 2 - 2 * d + n) + 1 := by have := hP.hn; omega
        rw [hexp, pow_succ]
        field_simp [hq0, pow_ne_zero _ hq0]
      rw [hLHS_mw, hRHS_mw, hfac] at hmw
      have h1 : (q : ℝ) * (n.choose mC : ℝ) = (n.choose mC : ℝ) + SL_A B K Qv mC := by
        have := congr_arg ((q : ℝ) * ·) hmw
        field_simp [hq0] at this; linarith
      linarith
    exact ⟨hQvH, hQvI, hQvTr, hB0, hBj0, hA0, hAj0, hAmC⟩
  obtain ⟨hPvH, hPvI, hPvTr, hPvB0, hPvBj0, hPvA0, hPvAj0, hPvAmC⟩ := hbasic i e v hv
  -- (2) Site- and vector-independence of all A_j(P_v) by strong induction on j ≤ n via MacWilliams!
  have huniq : ∀ (i' : Fin (n + 1)) (e' : Fin n ≃ {k : Fin (n + 1) // k ∈ ({i'} : Finset _)ᶜ})
      (v' : Fin q → ℂ), (∑ a : Fin q, normSqC (v' a) = 1) →
      ∀ j, j ≤ n → SL_A B K (oneSiteProj i' e' v' P) j = SL_A B K Pv j := by
    intro i' e' v' hv'
    obtain ⟨hQvH, _, _, hQvB0, hQvBj0, hQvA0, hQvAj0, _⟩ := hbasic i' e' v' hv'
    intro j
    induction j using Nat.strong_induction_on with
    | ind s ih =>
      intro hs
      by_cases hs0 : s = 0
      · subst hs0; rw [hQvA0, hPvA0]
      · by_cases hslt : s < mC
        · rw [hQvAj0 s (by omega) (by omega), hPvAj0 s (by omega) (by omega)]
        · -- s ≥ mC: n - s ≤ d - 2, so LHS of MacWilliams at s is C(n, s) for BOTH Qv and Pv!
          have hmw1 := quantum_macwilliams B K hKpos (oneSiteProj i' e' v' P) hQvH s hs
          have hmw2 := quantum_macwilliams B K hKpos Pv hPvH s hs
          have hns_le : n - s ≤ d - 2 := by dsimp [mC, qmdsMc] at hslt; have := hP.hn; omega
          have hL1 : ∑ r ∈ Finset.range (n - s + 1), ((n - r).choose s : ℝ) * SL_B B K (oneSiteProj i' e' v' P) r =
              (n.choose s : ℝ) := by
            rw [Finset.sum_eq_single 0]
            · simp [hQvB0]
            · intro r hr hr0; rw [Finset.mem_range] at hr
              rw [hQvBj0 r (by omega) (by omega), mul_zero]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          have hL2 : ∑ r ∈ Finset.range (n - s + 1), ((n - r).choose s : ℝ) * SL_B B K Pv r =
              (n.choose s : ℝ) := by
            rw [Finset.sum_eq_single 0]
            · simp [Pv, hPvB0]
            · intro r hr hr0; rw [Finset.mem_range] at hr
              rw [hPvBj0 r (by omega) (by omega), mul_zero]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          rw [hL1] at hmw1; rw [hL2] at hmw2
          have hfac_ne : (K : ℝ) * (q : ℝ) ^ (n : ℤ) / (q : ℝ) ^ (2 * s) ≠ 0 := by positivity
          have heq_sum : ∑ r ∈ Finset.range (s + 1), ((n - r).choose (n - s) : ℝ) * SL_A B K (oneSiteProj i' e' v' P) r =
              ∑ r ∈ Finset.range (s + 1), ((n - r).choose (n - s) : ℝ) * SL_A B K Pv r := by
            have := hmw1.symm.trans hmw2
            exact mul_left_cancel₀ hfac_ne this
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, one_mul] at heq_sum
          have hprev : ∑ r ∈ Finset.range s, ((n - r).choose (n - s) : ℝ) * SL_A B K (oneSiteProj i' e' v' P) r =
              ∑ r ∈ Finset.range s, ((n - r).choose (n - s) : ℝ) * SL_A B K Pv r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [ih r (Finset.mem_range.mp hr) (by have := Finset.mem_range.mp hr; omega)]
          linarith
  -- (3) Universal all-q su(q)-isotropy G^{(S)} = q I via projector_flat_marginal_gram!
  have hiso : ∀ S : Finset (Fin n), S.card = mC → ∀ α β,
      subsetGram B K i e P H S α β = if α = β then (q : ℂ) else 0 := by
    intro S hSc α β
    let S' : Finset (Fin (n + 1)) := S.image fun k => (e k).1
    have hS'_card : S'.card = mC := by
      rw [Finset.card_image_of_injective S (fun a b h => e.injective (Subtype.ext h)), hSc]
    have hi_not_S' : i ∉ S' := by
      intro h; rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
      have := Finset.mem_compl.mp (e k).2; exact this (Finset.mem_singleton.mpr hk)
    let Z : Finset (Fin (n + 1)) := (insert i S')ᶜ
    have hZ_card : Z.card = d - 2 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hi_not_S', hS'_card]
      dsimp [mC, qmdsMc]; have := hP.hn; omega
    -- Step 3a: For any γ with opSupp γ ⊂ S, Tr((H_α ⊗ E_γ) P) = 0 (since H_α is traceless and 1 ≤ wt ≤ mC)!
    have htr_sub_zero : ∀ (δ : Fin (q * q - 1)) (γ : BasisIdx n q), opSupp γ ⊆ S → opSupp γ ≠ S →
        (siteLiftOp i e (H δ) (tensorOp B γ) * P).trace = 0 := by
      intro δ γ hsub hne
      have hlt : opWt γ < mC := by
        rw [← hSc]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      rw [ueb_expand_single B (H δ), siteLiftOp_sum_left, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [siteLiftOp_smul_left, Matrix.smul_mul, Matrix.trace_smul, siteLiftOp_tensorOp]
      by_cases ha : a.1 = 0
      · have ha0 : a = ⟨0, by nlinarith [B.hq]⟩ := Fin.ext ha
        rw [ha0, B.U_zero, Matrix.conjTranspose_one, Matrix.one_mul, hH_tr δ, mul_zero, zero_smul]
      · have hwt := opWt_insertBasisIdx i e a γ
        rw [qmds_trace_E_mul_P_zero hP _ (by simp [ha] at hwt; omega) (by simp [ha] at hwt; omega), smul_zero]
    -- Therefore ∑_{opSupp γ = S} = ∑_{opSupp γ ⊆ S}!
    have hsum_eq : ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ = S),
          (siteLiftOp i e (H α) (tensorOp B γ) * P).trace *
            star (siteLiftOp i e (H β) (tensorOp B γ) * P).trace =
        ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ ⊆ S),
          (siteLiftOp i e (H α) (tensorOp B γ) * P).trace *
            star (siteLiftOp i e (H β) (tensorOp B γ) * P).trace := by
      symm
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ ⊆ S)) (fun γ => opSupp γ = S)]
      have h1 : (Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ ⊆ S)).filter (fun γ => opSupp γ = S) =
          Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ = S) := by
        ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ le_rfl, h⟩⟩
      have h0 : ∑ γ ∈ (Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ ⊆ S)).filter (fun γ => ¬opSupp γ = S),
          (siteLiftOp i e (H α) (tensorOp B γ) * P).trace *
            star (siteLiftOp i e (H β) (tensorOp B γ) * P).trace = 0 := by
        refine Finset.sum_eq_zero fun γ hγ => ?_
        rw [Finset.mem_filter, Finset.mem_filter] at hγ
        rw [htr_sub_zero α γ hγ.1.2 hγ.2, zero_mul]
      rw [h1, h0, add_zero]
    -- Step 3b: Define P' := q^{d-2} Tr_Z(P) on Fin q × SubConfig S' q!
    let eZc : (Fin q × SubConfig S' q) ≃ SubConfig Zᶜ q :=
      { toFun := fun p k =>
          if hk : k.1 = i then p.1
          else p.2 ⟨k.1, by
            have := Finset.mem_compl.mp k.2; simp only [Z, Finset.mem_compl, not_not,
              Finset.mem_insert] at this
            exact this.resolve_left hk⟩
        invFun := fun f =>
          (f ⟨i, by simp [Z]⟩, fun k => f ⟨k.1, by simp [Z, k.2]⟩)
        left_inv := fun ⟨a, x⟩ => Prod.ext (by simp)
          (funext fun k => by
            have hne : k.1 ≠ i := fun h => hi_not_S' (h ▸ k.2)
            simp [hne])
        right_inv := fun f => funext fun k => by
          by_cases hk : k.1 = i
          · simp [hk]; congr 1; exact Subtype.ext hk.symm
          · simp [hk] }
    let P' : Matrix (Fin q × SubConfig S' q) (Fin q × SubConfig S' q) ℂ :=
      ((q : ℂ) ^ (d - 2)) • Matrix.of fun p r => partialTrace Z P (eZc p) (eZc r)
    -- Step 3c: Express Tr((H_δ ⊗ E_γ) P) in terms of P' (for opSupp γ ⊆ S) and apply ueb_swap_identity on S!
    -- For any δ and γ with opSupp γ ⊆ S:
    -- Tr((H_δ ⊗ E_γ) P) = q^{-(d-2)} ∑_{a, b, x, y} (H_δ a b) * (∏_{k ∈ S} U_{γ k} (x (e k)) (y (e k))) * P' (b, y) (a, x)!
    have htr_P' : ∀ (δ : Fin (q * q - 1)) (γ : BasisIdx n q), opSupp γ ⊆ S →
        (siteLiftOp i e (H δ) (tensorOp B γ) * P).trace =
        ((q : ℂ) ^ (d - 2))⁻¹ * ∑ x : SubConfig S' q, ∑ y : SubConfig S' q,
          (∏ k : {k // k ∈ S}, B.U (γ k.1) (x ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
            (y ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) *
          (∑ a : Fin q, ∑ b : Fin q, H δ a b * P' (b, y) (a, x)) := by
      intro δ γ hsub
      let eFull : (SubConfig Z q × (Fin q × SubConfig S' q)) ≃ QConfig (n + 1) q :=
        { toFun := fun p => glueConfig Z p.1 (eZc p.2)
          invFun := fun x => (fun k => x k.1, eZc.symm (fun k => x k.1))
          left_inv := fun ⟨z, a, s⟩ => Prod.ext
            (funext fun k => by simp [glueConfig, k.2])
            (by
              have h1 : (fun k : {k // k ∈ Zᶜ} => glueConfig Z z (eZc (a, s)) k.1) = eZc (a, s) := by
                funext k; simp [glueConfig, Finset.mem_compl.mp k.2]
              dsimp only; rw [h1, eZc.symm_apply_apply])
          right_inv := fun x => funext fun k => by
            by_cases hk : k ∈ Z
            · simp [glueConfig, hk]
            · simp [glueConfig, hk, eZc.apply_symm_apply] }
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [← Equiv.sum_comp eFull]
      simp_rw [← Equiv.sum_comp eFull, Fintype.sum_prod_type]
      -- For z₁ ≠ z₂ on Z, siteLiftOp i e (H δ) (tensorOp B γ) vanishes (since opSupp γ ⊆ S means γ = 0 on Z)!
      have hSL_entry : ∀ (z₁ z₂ : SubConfig Z q) (a b : Fin q) (x y : SubConfig S' q),
          siteLiftOp i e (H δ) (tensorOp B γ) (eFull (z₁, (a, x))) (eFull (z₂, (b, y))) =
          (if z₁ = z₂ then (1 : ℂ) else 0) * H δ a b *
            ∏ k : {k // k ∈ S}, B.U (γ k.1) (x ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
              (y ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩) := by
        intro z₁ z₂ a b x y
        simp only [siteLiftOp, tensorOp, Matrix.of_apply]
        have hi1 : eFull (z₁, (a, x)) i = a := by simp [eFull, glueConfig, Z, eZc]
        have hi2 : eFull (z₂, (b, y)) i = b := by simp [eFull, glueConfig, Z, eZc]
        rw [hi1, hi2]
        -- Split ∏ k : Fin n into S and Sᶜ!
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n => k ∈ S)]
        have hS_prod : ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ∈ S),
              B.U (γ k) (eFull (z₁, (a, x)) (e k).1) (eFull (z₂, (b, y)) (e k).1) =
            ∏ k : {k // k ∈ S}, B.U (γ k.1) (x ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
              (y ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩) := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_attach S]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hmem : (e k.1).1 ∈ S' := Finset.mem_image_of_mem _ k.2
          have hnotZ : (e k.1).1 ∉ Z := by simp [Z, hmem]
          have hnei : (e k.1).1 ≠ i := fun h => hi_not_S' (h ▸ hmem)
          simp [eFull, glueConfig, hnotZ, eZc, hnei]
        have hSc_prod : ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ∉ S),
              B.U (γ k) (eFull (z₁, (a, x)) (e k).1) (eFull (z₂, (b, y)) (e k).1) =
            if z₁ = z₂ then (1 : ℂ) else 0 := by
          have hγ0 : ∀ k ∈ Finset.univ.filter (fun k : Fin n => k ∉ S),
              B.U (γ k) = 1 := fun k hk => by
            have hkns : k ∉ S := (Finset.mem_filter.mp hk).2
            have h0 : (γ k).1 = 0 := by
              by_contra hne; exact hkns (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
            rw [show γ k = ⟨0, by nlinarith [B.hq]⟩ from Fin.ext h0, B.U_zero]
          have hrew : ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ∉ S),
                B.U (γ k) (eFull (z₁, (a, x)) (e k).1) (eFull (z₂, (b, y)) (e k).1) =
              ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ∉ S),
                if eFull (z₁, (a, x)) (e k).1 = eFull (z₂, (b, y)) (e k).1 then (1 : ℂ) else 0 :=
            Finset.prod_congr rfl fun k hk => by rw [hγ0 k hk, Matrix.one_apply]
          rw [hrew]
          by_cases hz : z₁ = z₂
          · subst hz; rw [if_pos rfl]
            refine Finset.prod_eq_one fun k hk => ?_
            have hkns : k ∉ S := (Finset.mem_filter.mp hk).2
            have hmemZ : (e k).1 ∈ Z := by
              simp only [Z, Finset.mem_compl, Finset.mem_insert, not_or]
              refine ⟨by have := Finset.mem_compl.mp (e k).2; simpa using this, fun h => ?_⟩
              rcases Finset.mem_image.mp h with ⟨k', hk', heq⟩
              exact hkns ((e.injective (Subtype.ext heq)) ▸ hk')
            simp [eFull, glueConfig, hmemZ]
          · rw [if_neg hz]
            have hex : ∃ m : {m // m ∈ Z}, z₁ m ≠ z₂ m := by
              by_contra hall; push Not at hall; exact hz (funext hall)
            obtain ⟨⟨m, hmZ⟩, hne⟩ := hex
            have hm_nei : m ≠ i := fun h => by simp [Z, h] at hmZ
            let k0 : Fin n := e.symm ⟨m, by simp [hm_nei]⟩
            have hk0_ns : k0 ∉ S := by
              intro hkS
              have hmS' : m ∈ S' := Finset.mem_image.mpr ⟨k0, hkS, by simp [k0]⟩
              simp [Z, hmS'] at hmZ
            refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0_ns⟩) ?_
            have hek0 : (e k0).1 = m := by simp [k0]
            rw [hek0, if_neg]; simpa [eFull, glueConfig, hmZ] using hne
        rw [hS_prod, hSc_prod]; ring
      simp_rw [hSL_entry]
      -- Collapse z₂ = z₁ and sum over z₁ to form partialTrace Z P!
      have hcol : ∑ z₁ : SubConfig Z q, ∑ a : Fin q, ∑ x : SubConfig S' q,
            ∑ z₂ : SubConfig Z q, ∑ b : Fin q, ∑ y : SubConfig S' q,
              (if z₁ = z₂ then (1 : ℂ) else 0) * H δ a b *
                (∏ k : {k // k ∈ S}, B.U (γ k.1) (x ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                  (y ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) *
                P (eFull (z₂, (b, y))) (eFull (z₁, (a, x))) =
          ∑ x : SubConfig S' q, ∑ y : SubConfig S' q,
            (∏ k : {k // k ∈ S}, B.U (γ k.1) (x ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
              (y ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) *
            ∑ a : Fin q, ∑ b : Fin q, H δ a b * partialTrace Z P (eZc (b, y)) (eZc (a, x)) := by
        have hstep1 : ∀ z₁ a x,
            ∑ z₂ : SubConfig Z q, ∑ b : Fin q, ∑ y : SubConfig S' q,
              (if z₁ = z₂ then (1 : ℂ) else 0) * H δ a b *
                (∏ k : {k // k ∈ S}, B.U (γ k.1) (x ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                  (y ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) *
                P (eFull (z₂, (b, y))) (eFull (z₁, (a, x))) =
            ∑ b : Fin q, ∑ y : SubConfig S' q,
              H δ a b * (∏ k : {k // k ∈ S}, B.U (γ k.1) (x ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                (y ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) *
                P (eFull (z₁, (b, y))) (eFull (z₁, (a, x))) := by
          intro z₁ a x
          rw [Finset.sum_eq_single z₁]
          · simp
          · intro z₂ _ hne; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ z₁) h
        simp_rw [hstep1]
        -- Move x, y outermost and z₁ innermost
        rw [Finset.sum_comm]
        trans ∑ a : Fin q, ∑ x : SubConfig S' q, ∑ b : Fin q, ∑ y : SubConfig S' q,
            (∏ k : {k // k ∈ S}, B.U (γ k.1) (x ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
              (y ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) *
            (H δ a b * partialTrace Z P (eZc (b, y)) (eZc (a, x)))
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          simp only [partialTrace, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₁ _ => by dsimp [eFull]; ring
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          trans ∑ a : Fin q, ∑ y : SubConfig S' q, ∑ b : Fin q,
              (∏ k : {k // k ∈ S}, B.U (γ k.1) (x ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                (y ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) *
              (H δ a b * partialTrace Z P (eZc (b, y)) (eZc (a, x)))
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      rw [hcol]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, mul_comm ((q : ℂ) ^ (d - 2))⁻¹, mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      simp only [P', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      field_simp [pow_ne_zero _ hq0C]
    -- Step 3d: Verify P' satisfies the hypotheses of projector_flat_marginal_gram with K' = q^{mC - 1}!
    let K' := q ^ (mC - 1)
    have hK'_eq : K * q ^ (d - 2) = K' := by
      simp only [K, K', qmdsK, mC, qmdsMc, ← pow_add]
      congr 1; have := hP.hn; omega
    have hcard_S' : Fintype.card (SubConfig S' q) = q * K' := by
      simp only [SubConfig, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, hS'_card, K']
      have hmc1 : 1 ≤ mC := by dsimp [mC, qmdsMc]; have := hP.hn; omega
      conv_lhs => rw [show mC = (mC - 1) + 1 by omega, pow_succ, mul_comm]
    obtain ⟨hPiH, hPiI, hPiTr⟩ := qmds_twirl_proj hP Z (by omega)
    have hP'_herm : P'ᴴ = P' := by
      ext p r
      simp only [Matrix.conjTranspose_apply, P', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        star_mul', map_pow, Complex.star_def, Complex.conj_natCast]
      have h1 := congr_fun (congr_fun (partialTrace_herm Z P hP.herm) (eZc p)) (eZc r)
      simpa [Matrix.conjTranspose_apply] using congr_arg ((q : ℂ) ^ (d - 2) * ·) h1
    have hP'_idem : P' * P' = P' := by
      -- Extract from liftedReduced Z P * liftedReduced Z P = liftedReduced Z P at z0 : SubConfig Z q!
      let z0 : SubConfig Z q := fun _ => ⟨0, by have := B.hq; omega⟩
      ext p r
      have h1 := congr_fun (congr_fun hPiI (glueConfig Z z0 (eZc p))) (glueConfig Z z0 (eZc r))
      simp only [Matrix.mul_apply, liftedReduced, liftOp, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, hZ_card] at h1
      let eG : (SubConfig Z q × SubConfig Zᶜ q) ≃ QConfig (n + 1) q :=
        { toFun := fun q' => glueConfig Z q'.1 q'.2
          invFun := fun x => (fun k => x k.1, fun k => x k.1)
          left_inv := fun ⟨z, w⟩ => Prod.ext (funext fun k => by simp [glueConfig, k.2])
            (funext fun k => by simp [glueConfig, Finset.mem_compl.mp k.2])
          right_inv := fun x => funext fun k => by by_cases hk : k ∈ Z <;> simp [glueConfig, hk] }
      rw [← Equiv.sum_comp eG, Fintype.sum_prod_type] at h1
      rw [Finset.sum_eq_single z0] at h1
      · have hc0 : ∀ k : {k // k ∈ Z}, glueConfig Z z0 (eZc p) k.1 = glueConfig Z z0 (eZc r) k.1 :=
          fun k => by simp [glueConfig, k.2]
        have hp' : (fun k : {k // k ∈ Zᶜ} => glueConfig Z z0 (eZc p) k.1) = eZc p := by
          funext k; simp [glueConfig, Finset.mem_compl.mp k.2]
        have hr' : (fun k : {k // k ∈ Zᶜ} => glueConfig Z z0 (eZc r) k.1) = eZc r := by
          funext k; simp [glueConfig, Finset.mem_compl.mp k.2]
        rw [if_pos hc0, one_mul, hp', hr'] at h1
        simp only [Matrix.mul_apply, P', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        rw [Equiv.sum_comp eZc (fun w => ((q : ℂ) ^ (d - 2) * partialTrace Z P (eZc p) w) *
            ((q : ℂ) ^ (d - 2) * partialTrace Z P w (eZc r)))]
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun w _ => ?_
        have hcw1 : ∀ k : {k // k ∈ Z}, glueConfig Z z0 (eZc p) k.1 = eG (z0, w) k.1 :=
          fun k => by simp [eG, glueConfig, k.2]
        have hcw2 : ∀ k : {k // k ∈ Z}, eG (z0, w) k.1 = glueConfig Z z0 (eZc r) k.1 :=
          fun k => by simp [eG, glueConfig, k.2]
        have hw' : (fun k : {k // k ∈ Zᶜ} => eG (z0, w) k.1) = w := by
          funext k; simp [eG, glueConfig, Finset.mem_compl.mp k.2]
        rw [if_pos hcw1, if_pos hcw2, one_mul, one_mul, hw']
      · intro z _ hne
        refine Finset.sum_eq_zero fun w _ => ?_
        have hnot : ¬ ∀ k : {k // k ∈ Z}, glueConfig Z z0 (eZc p) k.1 = eG (z, w) k.1 := by
          intro hall; apply hne; funext k
          have := hall k; simp [eG, glueConfig, k.2] at this; exact this.symm
        rw [if_neg hnot]; ring
      · intro h; exact absurd (Finset.mem_univ z0) h
    have hP'_tr : P'.trace = (K' : ℂ) := by
      simp only [P', Matrix.trace_smul, smul_eq_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Equiv.sum_comp eZc (fun w => partialTrace Z P w w)]
      have htrZ : (∑ w : SubConfig Zᶜ q, partialTrace Z P w w) = (K : ℂ) := by
        simpa [K, qmdsK, Matrix.trace, Matrix.diag] using (trace_partialTrace Z P).trans hP.trace_eq
      rw [htrZ, ← hK'_eq]; push_cast; ring
    have hP'_flat : ∀ x y : SubConfig S' q,
        ∑ a : Fin q, P' (a, x) (a, y) = if x = y then (q : ℂ)⁻¹ else 0 := by
      intro x y
      -- ∑_a P' (a, x) (a, y) = q^{d-2} * (partialTrace S'ᶜ P) x y = q^{d-2} * (K / q^{mC}) δ_{x,y} = q⁻¹ δ_{x,y}!
      have hflatS' := qmds_flat_marginal hP S' (by omega)
      have hsum_pt : ∑ a : Fin q, partialTrace Z P (eZc (a, x)) (eZc (a, y)) =
          partialTrace S'ᶜ P (fun k => x ⟨k.1, by simpa using k.2⟩) (fun k => y ⟨k.1, by simpa using k.2⟩) := by
        simp only [partialTrace, Matrix.of_apply]
        let eSplit : (Fin q × SubConfig Z q) ≃ SubConfig S'ᶜ q :=
          { toFun := fun p k =>
              if hk : k.1 = i then p.1
              else p.2 ⟨k.1, by
                have hkns : k.1 ∉ S' := Finset.mem_compl.mp k.2
                simp [Z, hk, hkns]⟩
            invFun := fun z =>
              (z ⟨i, Finset.mem_compl.mpr hi_not_S'⟩,
               fun k => z ⟨k.1, Finset.mem_compl.mpr (fun h => by
                 have := Finset.mem_compl.mp k.2; exact this (Finset.mem_insert_of_mem h))⟩)
            left_inv := fun ⟨a, z⟩ => Prod.ext (by simp)
              (funext fun k => by
                have hnei : k.1 ≠ i := fun h => by
                  have := Finset.mem_compl.mp k.2; exact this (h ▸ Finset.mem_insert_self i S')
                simp [hnei])
            right_inv := fun z => funext fun k => by
              by_cases hk : k.1 = i
              · simp [hk]; congr 1; exact Subtype.ext hk.symm
              · simp [hk] }
        rw [← Fintype.sum_prod_type (f := fun p : Fin q × SubConfig Z q =>
          P (glueConfig Z p.2 (eZc (p.1, x))) (glueConfig Z p.2 (eZc (p.1, y)))),
          ← Equiv.sum_comp eSplit.symm]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hg : ∀ (s : SubConfig S' q),
            glueConfig Z (eSplit.symm z).2 (eZc ((eSplit.symm z).1, s)) =
            glueConfig S'ᶜ z (fun k => s ⟨k.1, by simpa using k.2⟩) := by
          intro s; funext k
          by_cases hkZ : k ∈ Z
          · have hkns : k ∉ S' := fun h => by simp [Z, h] at hkZ
            have hnei : k ≠ i := fun h => by simp [Z, h] at hkZ
            simp [glueConfig, hkZ, hkns, eSplit]
          · by_cases hki : k = i
            · subst hki; simp [glueConfig, hkZ, eZc, eSplit, hi_not_S']
            · have hkS' : k ∈ S' := by
                simp only [Z, Finset.mem_compl, not_not, Finset.mem_insert] at hkZ
                exact hkZ.resolve_left hki
              simp [glueConfig, hkZ, eZc, hki, hkS']
        rw [hg x, hg y]
      simp only [P', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum, hsum_pt]
      have h1 := congr_fun (congr_fun hflatS' (fun k => x ⟨k.1, by simpa using k.2⟩))
        (fun k => y ⟨k.1, by simpa using k.2⟩)
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
      rw [h1, hS'_card]
      have hiff : ((fun k : {k // k ∈ S'ᶜᶜ} => x ⟨k.1, by simpa using k.2⟩) =
          (fun k : {k // k ∈ S'ᶜᶜ} => y ⟨k.1, by simpa using k.2⟩)) ↔ x = y := by
        constructor
        · intro h; funext k; have := congr_fun h ⟨k.1, by simpa using k.2⟩; simpa using this
        · rintro rfl; rfl
      have hcoeff : (q : ℂ) ^ (d - 2) * ((K : ℂ) / (q : ℂ) ^ mC) = (q : ℂ)⁻¹ := by
        have hqpow : (q : ℂ) ^ mC = (q : ℂ) * (q : ℂ) ^ (mC - 1) := by
          have hmc1 : 1 ≤ mC := by dsimp [mC, qmdsMc]; have := hP.hn; omega
          conv_lhs => rw [show mC = (mC - 1) + 1 by omega, pow_succ, mul_comm]
        have hK'C : (q : ℂ) ^ (d - 2) * (K : ℂ) = (q : ℂ) ^ (mC - 1) := by
          have := congr_arg (Nat.cast (R := ℂ)) hK'_eq
          simp only [K', Nat.cast_mul, Nat.cast_pow] at this; rw [mul_comm]; exact this
        rw [hqpow, mul_div_assoc', hK'C]; field_simp [hq0C, pow_ne_zero _ hq0C]
      by_cases hxy : x = y
      · rw [if_pos hxy, if_pos (hiff.mpr hxy), mul_one, hcoeff]
      · rw [if_neg hxy, if_neg (mt hiff.mp hxy), mul_zero, mul_zero]
    -- Step 3e: Evaluate subsetGram using hsum_eq, htr_P', ueb_swap_identity on S, and projector_flat_marginal_gram!
    simp only [subsetGram, hsum_eq]
    -- Rewrite ∑_{opSupp γ ⊆ S} via equivalence ({k // k ∈ S} → Fin (q*q)) ≃ {γ // opSupp γ ⊆ S}!
    let X : Fin (q * q - 1) → SubConfig S' q → SubConfig S' q → ℂ := fun δ x y =>
      ∑ a : Fin q, ∑ b : Fin q, H δ a b * P' (b, y) (a, x)
    have hswapS : ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ ⊆ S),
          (siteLiftOp i e (H α) (tensorOp B γ) * P).trace *
            star (siteLiftOp i e (H β) (tensorOp B γ) * P).trace =
        ((q : ℂ) ^ (d - 2))⁻¹ * ((q : ℂ) ^ (d - 2))⁻¹ * (q : ℂ) ^ mC *
          ∑ x : SubConfig S' q, ∑ y : SubConfig S' q, X α x y * star (X β x y) := by
      have hterm : ∀ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ ⊆ S),
          (siteLiftOp i e (H α) (tensorOp B γ) * P).trace *
            star (siteLiftOp i e (H β) (tensorOp B γ) * P).trace =
          ((q : ℂ) ^ (d - 2))⁻¹ * ((q : ℂ) ^ (d - 2))⁻¹ *
            ∑ x₁ : SubConfig S' q, ∑ y₁ : SubConfig S' q, ∑ x₂ : SubConfig S' q, ∑ y₂ : SubConfig S' q,
              (X α x₁ y₁ * star (X β x₂ y₂)) *
              ∏ k : {k // k ∈ S},
                (B.U (γ k.1) (x₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                    (y₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩) *
                 star (B.U (γ k.1) (x₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                    (y₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩))) := by
        intro γ hγ
        have hsub := (Finset.mem_filter.mp hγ).2
        rw [htr_P' α γ hsub, htr_P' β γ hsub]
        have hstar_q : star (((q : ℂ) ^ (d - 2))⁻¹) = ((q : ℂ) ^ (d - 2))⁻¹ := by simp
        rw [star_mul', hstar_q]
        have hstar_R : star (∑ x₂ : SubConfig S' q, ∑ y₂ : SubConfig S' q,
              (∏ k : {k // k ∈ S}, B.U (γ k.1) (x₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                (y₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) * X β x₂ y₂) =
            ∑ x₂ : SubConfig S' q, ∑ y₂ : SubConfig S' q,
              (∏ k : {k // k ∈ S}, star (B.U (γ k.1) (x₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                (y₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩))) * star (X β x₂ y₂) := by
          rw [star_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [star_sum]; refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [star_mul', star_prod]
        rw [hstar_R]
        calc (((q : ℂ) ^ (d - 2))⁻¹ * ∑ x₁ : SubConfig S' q, ∑ y₁ : SubConfig S' q,
                (∏ k : {k // k ∈ S}, B.U (γ k.1) (x₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                  (y₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) * X α x₁ y₁) *
              (((q : ℂ) ^ (d - 2))⁻¹ * ∑ x₂ : SubConfig S' q, ∑ y₂ : SubConfig S' q,
                (∏ k : {k // k ∈ S}, star (B.U (γ k.1) (x₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                  (y₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩))) * star (X β x₂ y₂))
            = ((q : ℂ) ^ (d - 2))⁻¹ * ((q : ℂ) ^ (d - 2))⁻¹ *
              ((∑ x₁ : SubConfig S' q, ∑ y₁ : SubConfig S' q,
                (∏ k : {k // k ∈ S}, B.U (γ k.1) (x₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                  (y₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)) * X α x₁ y₁) *
               (∑ x₂ : SubConfig S' q, ∑ y₂ : SubConfig S' q,
                (∏ k : {k // k ∈ S}, star (B.U (γ k.1) (x₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                  (y₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩))) * star (X β x₂ y₂))) := by ring
          _ = _ := by
            refine congr_arg (((q : ℂ) ^ (d - 2))⁻¹ * ((q : ℂ) ^ (d - 2))⁻¹ * ·) ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [Finset.prod_mul_distrib]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      conv_rhs => rw [mul_assoc]
      refine congr_arg (((q : ℂ) ^ (d - 2))⁻¹ * ((q : ℂ) ^ (d - 2))⁻¹ * ·) ?_
      -- Swap ∑ γ inside and evaluate ∑_{supp(γ) ⊆ S} ∏_{k ∈ S} U_{γ k}(x₁, y₁) star(U_{γ k}(x₂, y₂)) = q^mC δ_{x₁,x₂} δ_{y₁,y₂}!
      let eγ : ({k // k ∈ S} → Fin (q * q)) ≃ {γ : BasisIdx n q // opSupp γ ⊆ S} :=
        { toFun := fun f => ⟨fun k => if hk : k ∈ S then f ⟨k, hk⟩ else ⟨0, by nlinarith [B.hq]⟩, by
            intro k hk; simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            by_contra hns; simp [hns] at hk⟩
          invFun := fun γ k => γ.1 k.1
          left_inv := fun f => funext fun k => by simp [k.2]
          right_inv := fun γ => Subtype.ext (funext fun k => by
            by_cases hk : k ∈ S
            · simp [hk]
            · simp only [hk, ↓reduceDIte]
              have h0 : (γ.1 k).1 = 0 := by
                by_contra hne; exact hk (γ.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
              exact Fin.ext h0.symm) }
      have hreidx : ∀ g : BasisIdx n q → ℂ,
          ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ ⊆ S), g γ =
          ∑ f : ({k // k ∈ S} → Fin (q * q)), g (eγ f).1 := by
        intro g
        rw [← Finset.sum_attach (Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ ⊆ S))]
        refine (Finset.sum_bij (fun f _ => ⟨(eγ f).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eγ f).2⟩⟩)
          ?_ ?_ ?_ (fun _ _ => rfl)).symm
        · intro _ _; exact Finset.mem_attach _ _
        · intro f₁ _ f₂ _ heq
          have hv : (eγ f₁).1 = (eγ f₂).1 :=
            congr_arg (fun x : {γ // γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opSupp γ ⊆ S)} => x.1) heq
          exact eγ.injective (Subtype.ext hv)
        · intro ⟨γ, hγ⟩ _
          refine ⟨eγ.symm ⟨γ, (Finset.mem_filter.mp hγ).2⟩, Finset.mem_univ _, Subtype.ext ?_⟩
          exact congr_arg (fun x : {γ : BasisIdx n q // opSupp γ ⊆ S} => x.1)
            (eγ.apply_symm_apply ⟨γ, (Finset.mem_filter.mp hγ).2⟩)
      rw [hreidx]
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ x₂ : SubConfig S' q, ∑ y₂ : SubConfig S' q,
          (X α x₁ y₁ * star (X β x₂ y₂)) *
            (if x₁ = x₂ ∧ y₁ = y₂ then (q : ℂ) ^ mC else 0)
      · refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [← Finset.mul_sum]; congr 1
        have hfeq : ∀ f : {k // k ∈ S} → Fin (q * q),
            ∏ k : {k // k ∈ S}, (B.U ((eγ f).1 k.1) (x₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                (y₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩) *
              star (B.U ((eγ f).1 k.1) (x₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                (y₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩))) =
            ∏ k : {k // k ∈ S}, (B.U (f k) (x₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                (y₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩) *
              star (B.U (f k) (x₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
                (y₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩))) :=
          fun f => Finset.prod_congr rfl fun k _ => by simp [eγ, k.2]
        simp_rw [hfeq]
        rw [← Fintype.prod_sum (fun (k : {k // k ∈ S}) (a : Fin (q * q)) =>
          B.U a (x₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
              (y₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩) *
            star (B.U a (x₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)
              (y₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩)))]
        simp_rw [ueb_swap_identity]
        by_cases hxy : x₁ = x₂ ∧ y₁ = y₂
        · rcases hxy with ⟨rfl, rfl⟩
          simp [Finset.prod_const, hSc]
        · rw [if_neg hxy]
          have hex : ∃ k : {k // k ∈ S},
              ¬(x₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩ = x₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩ ∧
                y₁ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩ = y₂ ⟨(e k.1).1, Finset.mem_image_of_mem _ k.2⟩) := by
            by_contra hall; push Not at hall
            apply hxy; constructor <;> funext m
            · rcases Finset.mem_image.mp m.2 with ⟨k, hkS, hkEq⟩
              have h1 := (hall ⟨k, hkS⟩).1
              have hm : (⟨(e k).1, Finset.mem_image_of_mem _ hkS⟩ : {m // m ∈ S'}) = m := Subtype.ext hkEq
              rwa [hm] at h1
            · rcases Finset.mem_image.mp m.2 with ⟨k, hkS, hkEq⟩
              have h2 := (hall ⟨k, hkS⟩).2
              have hm : (⟨(e k).1, Finset.mem_image_of_mem _ hkS⟩ : {m // m ∈ S'}) = m := Subtype.ext hkEq
              rwa [hm] at h2
          obtain ⟨k, hk⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
      · rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single y₁]
          · simp [mul_comm]
          · intro y₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ y₁) h
        · intro x₂ _ hne; exact Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ x₁) h
    -- Now evaluate ∑ x y, X α x y * star (X β x y) = (K' / q²) * δ_{α, β} using projector_flat_marginal_gram!
    have hXsum : ∑ x : SubConfig S' q, ∑ y : SubConfig S' q, X α x y * star (X β x y) =
        if α = β then (K' : ℂ) / ((q : ℂ) ^ 2) else 0 := by
      have hterm : ∀ x y : SubConfig S' q,
          X α x y * star (X β x y) =
          ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d_idx : Fin q,
            (H α a b * star (H β c d_idx)) * (P' (b, y) (a, x) * P' (c, x) (d_idx, y)) := by
        intro x y
        simp only [X, star_sum, star_mul']
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d_idx _ => ?_
        have hPh := congr_fun (congr_fun hP'_herm (c, x)) (d_idx, y)
        simp only [Matrix.conjTranspose_apply] at hPh
        rw [hPh]; ring
      simp_rw [hterm]
      -- Swap (x, y) inside (a, b, c, d_idx) and apply projector_flat_marginal_gram!
      have hswapXY : ∑ x : SubConfig S' q, ∑ y : SubConfig S' q,
          ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d_idx : Fin q,
            (H α a b * star (H β c d_idx)) * (P' (b, y) (a, x) * P' (c, x) (d_idx, y)) =
          ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d_idx : Fin q,
            (H α a b * star (H β c d_idx)) *
              (∑ y : SubConfig S' q, ∑ x : SubConfig S' q, P' (b, y) (a, x) * P' (c, x) (d_idx, y)) := by
        rw [Finset.sum_comm]
        trans ∑ y : SubConfig S' q, ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d_idx : Fin q,
            ∑ x : SubConfig S' q, (H α a b * star (H β c d_idx)) * (P' (b, y) (a, x) * P' (c, x) (d_idx, y))
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d_idx _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
      rw [hswapXY]
      have hgram : ∀ a b c d_idx : Fin q,
          ∑ y : SubConfig S' q, ∑ x : SubConfig S' q, P' (b, y) (a, x) * P' (c, x) (d_idx, y) =
          if b = d_idx ∧ a = c then (K' : ℂ) / ((q : ℂ) ^ 2) else 0 :=
        fun a b c d_idx =>
          projector_flat_marginal_gram (by have := B.hq; omega) hcard_S' P' hP'_herm hP'_idem hP'_tr hP'_flat b a d_idx c
      simp_rw [hgram]
      have hcol : ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d_idx : Fin q,
          (H α a b * star (H β c d_idx)) * (if b = d_idx ∧ a = c then (K' : ℂ) / ((q : ℂ) ^ 2) else 0) =
          ((K' : ℂ) / ((q : ℂ) ^ 2)) * ((H β)ᴴ * H α).trace := by
        have htr : ((H β)ᴴ * H α).trace = ∑ a : Fin q, ∑ b : Fin q, H α a b * star (H β a b) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [htr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [mul_comm]
          · intro d_idx _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro c _ hne; exact Finset.sum_eq_zero fun d_idx _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hcol, hH_ortho β α]
      by_cases hαβ : α = β
      · subst hαβ; simp
      · simp [hαβ, Ne.symm hαβ]
    rw [hswapS, hXsum]
    by_cases hαβ : α = β
    · rw [if_pos hαβ, if_pos hαβ]
      -- Simplify: (q^2 / K^2) * q^{-(d-2)} * q^{-(d-2)} * q^{mC} * (K' / q^2) = q!
      have hK'C : (K : ℂ) * (q : ℂ) ^ (d - 2) = (K' : ℂ) := by
        have := congr_arg (Nat.cast (R := ℂ)) hK'_eq
        simpa [Nat.cast_mul, Nat.cast_pow] using this
      have hqpow : (q : ℂ) ^ mC = (q : ℂ) * (K' : ℂ) := by
        have hmc1 : 1 ≤ mC := by dsimp [mC, qmdsMc]; have := hP.hn; omega
        simp only [K', Nat.cast_pow]
        conv_lhs => rw [show mC = (mC - 1) + 1 by omega, pow_succ, mul_comm]
      have hK'0 : (K' : ℂ) ≠ 0 := by
        rw [← hK'C]; exact mul_ne_zero hK0C (pow_ne_zero _ hq0C)
      rw [hqpow, ← hK'C]
      field_simp [hq0C, hK0C, pow_ne_zero _ hq0C]
    · simp [hαβ]
  have htot : ∀ α β, totalGram B K i e P H mC α β =
      if α = β then (q : ℂ) * (n.choose mC : ℂ) else 0 := by
    intro α β
    simp only [totalGram]
    trans ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard mC, (if α = β then (q : ℂ) else 0)
    · exact Finset.sum_congr rfl fun S hS => hiso S (Finset.mem_powersetCard.mp hS).2 α β
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      split_ifs <;> simp [mul_comm]
  exact ⟨hPvH, hPvI, hPvTr, hPvB0, hPvBj0, hPvA0, hPvAj0, hPvAmC, huniq, hiso, htot⟩

/-! ### Two-Site Pure-Projection Infrastructure (Parts 4B & 4C of Theorem 2(c)) -/

/-- Equivalence splitting `QConfig (n + 2) q` into two distinct sites `{i, j}` and the remaining `n` sites. -/
def eCfg2 {n q : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ}) :
    ((Fin q × Fin q) × QConfig n q) ≃ QConfig (n + 2) q where
  toFun p k :=
    if hk1 : k = i then p.1.1
    else if hk2 : k = j then p.1.2
    else p.2 (e.symm ⟨k, by simp [hk1, hk2]⟩)
  invFun x := ((x i, x j), fun k => x (e k).1)
  left_inv := by
    rintro ⟨⟨a, b⟩, x⟩
    refine Prod.ext (Prod.ext (by simp) (by simp [hij.symm])) (funext fun k => ?_)
    have hmem := Finset.mem_compl.mp (e k).2
    have hne1 : (e k).1 ≠ i := fun h => hmem (by simp [h])
    have hne2 : (e k).1 ≠ j := fun h => hmem (by simp [h])
    simp [hne1, hne2]
  right_inv x := funext fun k => by
    by_cases hk1 : k = i
    · subst hk1; simp
    · by_cases hk2 : k = j
      · subst hk2; simp [hk1]
      · simp [hk1, hk2]

/-- Two-site pure-state projected operator `P_ψ := q² ⟨ψ|_{i,j} P |ψ⟩_{i,j}` on the remaining `n` sites. -/
noncomputable def twoSiteProj {n q : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (ψ : Fin q × Fin q → ℂ) (P : Op (n + 2) q) : Op n q :=
  ((q : ℂ) ^ 2) • Matrix.of fun x y =>
    ∑ p₁ : Fin q × Fin q, ∑ p₂ : Fin q × Fin q,
      star (ψ p₁) * ψ p₂ * P (eCfg2 i j hij e (p₁, x)) (eCfg2 i j hij e (p₂, y))

/-- Rank-one projector `|ψ⟩⟨ψ|` on `ℂ^q ⊗ ℂ^q`. -/
def rankOne2 {q : ℕ} (ψ : Fin q × Fin q → ℂ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun p₁ p₂ => ψ p₁ * star (ψ p₂)

/-- Tensor product of two single-site basis operators `U_a ⊗ U_b` on `Fin q × Fin q`. -/
def tensorPairOp {q : ℕ} (B : UnitaryErrorBasis q) (a b : Fin (q * q)) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun p₁ p₂ => B.U a p₁.1 p₂.1 * B.U b p₁.2 p₂.2

/-- Lift `A_{i,j} ⊗ E_{rest}` to an operator on `n + 2` sites. -/
def twoSiteLiftOp {n q : ℕ} (i j : Fin (n + 2)) (_hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (E : Op n q) : Op (n + 2) q :=
  Matrix.of fun x y => A (x i, x j) (y i, y j) * E (fun k => x (e k).1) (fun k => y (e k).1)

/-- Insert single-site basis indices `a` at `i` and `b` at `j` into `γ : BasisIdx n q`. -/
def insertBasisIdx2 {n q : ℕ} (i j : Fin (n + 2)) (_hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (a b : Fin (q * q)) (γ : BasisIdx n q) : BasisIdx (n + 2) q :=
  fun k =>
    if hk1 : k = i then a
    else if hk2 : k = j then b
    else γ (e.symm ⟨k, by simp [hk1, hk2]⟩)

lemma twoSiteLiftOp_sum_left {n q : ℕ} {ι : Type*} (s : Finset ι)
    (i j : Fin (n + 2)) (hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (f : ι → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (E : Op n q) :
    twoSiteLiftOp i j hij e (∑ α ∈ s, f α) E = ∑ α ∈ s, twoSiteLiftOp i j hij e (f α) E := by
  ext x y; simp [twoSiteLiftOp, Matrix.sum_apply, Finset.sum_mul]

lemma twoSiteLiftOp_smul_left {n q : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (c : ℂ) (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (E : Op n q) :
    twoSiteLiftOp i j hij e (c • A) E = c • twoSiteLiftOp i j hij e A E := by
  ext x y; simp [twoSiteLiftOp, mul_assoc]

lemma twoSiteLiftOp_tensorOp {n q : ℕ} (B : UnitaryErrorBasis q)
    (i j : Fin (n + 2)) (hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (a b : Fin (q * q)) (γ : BasisIdx n q) :
    twoSiteLiftOp i j hij e (tensorPairOp B a b) (tensorOp B γ) =
      tensorOp B (insertBasisIdx2 i j hij e a b γ) := by
  ext x y
  simp only [twoSiteLiftOp, tensorPairOp, tensorOp, Matrix.of_apply, insertBasisIdx2]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  simp only [↓reduceDIte, hij.symm, ← mul_assoc]
  congr 1
  refine Finset.prod_bij (fun k _ => (e k).1) ?_ ?_ ?_ ?_
  · intro k _
    have hmem := Finset.mem_compl.mp (e k).2
    have hne1 : (e k).1 ≠ i := fun h => hmem (by simp [h])
    have hne2 : (e k).1 ≠ j := fun h => hmem (by simp [h])
    exact Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩⟩
  · intro k₁ _ k₂ _ heq; exact e.injective (Subtype.ext heq)
  · intro m hm
    have hne2 : m ≠ j := (Finset.mem_erase.mp hm).1
    have hne1 : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    exact ⟨e.symm ⟨m, by simp [hne1, hne2]⟩, Finset.mem_univ _, by simp⟩
  · intro k _
    have hmem := Finset.mem_compl.mp (e k).2
    have hne1 : (e k).1 ≠ i := fun h => hmem (by simp [h])
    have hne2 : (e k).1 ≠ j := fun h => hmem (by simp [h])
    simp [hne1, hne2]

lemma opWt_insertBasisIdx2 {n q : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (a b : Fin (q * q)) (γ : BasisIdx n q) :
    opWt (insertBasisIdx2 i j hij e a b γ) =
      opWt γ + (if a.1 = 0 then 0 else 1) + (if b.1 = 0 then 0 else 1) := by
  simp only [opWt]
  let Si : Finset (Fin (n + 2)) := if a.1 = 0 then ∅ else {i}
  let Sj : Finset (Fin (n + 2)) := if b.1 = 0 then ∅ else {j}
  let Sγ : Finset (Fin (n + 2)) := (opSupp γ).image (fun k => (e k).1)
  have himg : opSupp (insertBasisIdx2 i j hij e a b γ) = Si ∪ (Sj ∪ Sγ) := by
    ext k
    simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Sγ]
    by_cases hk1 : k = i
    · subst hk1
      have hnj : k ∉ Sj := by dsimp [Sj]; split_ifs <;> simp [hij]
      have hng : ∀ x : Fin n, (e x).1 ≠ k := fun x => by
        have := Finset.mem_compl.mp (e x).2; intro h; exact this (by simp [h])
      simp only [insertBasisIdx2, ↓reduceDIte, hnj, hng, and_false, exists_false, or_false]
      dsimp [Si]; split_ifs with ha <;> simp [ha]
    · by_cases hk2 : k = j
      · subst hk2
        have hni : k ∉ Si := by dsimp [Si]; split_ifs <;> simp [hk1]
        have hng : ∀ x : Fin n, (e x).1 ≠ k := fun x => by
          have := Finset.mem_compl.mp (e x).2; intro h; exact this (by simp [h])
        simp only [insertBasisIdx2, hk1, ↓reduceDIte, hni, hng, and_false, exists_false, false_or, or_false]
        dsimp [Sj]; split_ifs with hb <;> simp [hb]
      · have hni : k ∉ Si := by dsimp [Si]; split_ifs <;> simp [hk1]
        have hnj : k ∉ Sj := by dsimp [Sj]; split_ifs <;> simp [hk2]
        simp only [insertBasisIdx2, hk1, hk2, ↓reduceDIte, hni, hnj, false_or]
        constructor
        · intro h; exact ⟨e.symm ⟨k, by simp [hk1, hk2]⟩, h, by simp⟩
        · rintro ⟨x, hx, rfl⟩; simpa using hx
  have hd_ij : Disjoint Sj Sγ := by
    dsimp [Sj, Sγ]; split_ifs
    · exact Finset.disjoint_empty_left _
    · rw [Finset.disjoint_singleton_left]; intro h
      rcases Finset.mem_image.mp h with ⟨x, _, hx⟩
      exact Finset.mem_compl.mp (e x).2 (by simp [hx])
  have hd_i : Disjoint Si (Sj ∪ Sγ) := by
    dsimp [Si, Sj, Sγ]; split_ifs
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
    · rw [Finset.disjoint_singleton_left]; intro h
      simp only [Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_image] at h
      rcases h with ⟨x, _, hx⟩
      exact Finset.mem_compl.mp (e x).2 (by simp [hx])
    · rw [Finset.disjoint_singleton_left]; intro h
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at h
      rcases h with h1 | ⟨x, _, hx⟩
      · exact hij h1
      · exact Finset.mem_compl.mp (e x).2 (by simp [hx])
  rw [himg, Finset.card_union_of_disjoint hd_i, Finset.card_union_of_disjoint hd_ij,
      Finset.card_image_of_injective _ (fun x y h => e.injective (Subtype.ext h))]
  dsimp [Si, Sj]; split_ifs <;> simp <;> omega

/-- Expand any two-site operator `A` on `Fin q × Fin q` in the product UEB `{U_a ⊗ U_b}`. -/
lemma ueb_expand_pair {q : ℕ} (B : UnitaryErrorBasis q)
    (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    A = ∑ a : Fin (q * q), ∑ b : Fin (q * q),
      (((q : ℂ) ^ 2)⁻¹ * (A * (tensorPairOp B a b)ᴴ).trace) • tensorPairOp B a b := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by have := B.hq; omega : q ≠ 0)
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, tensorPairOp, Matrix.of_apply, star_mul']
  simp_rw [Fintype.sum_prod_type]
  trans ((q : ℂ) ^ 2)⁻¹ * ∑ x₁ : Fin q, ∑ x₂ : Fin q, ∑ y₁ : Fin q, ∑ y₂ : Fin q,
      A (x₁, x₂) (y₁, y₂) *
        ((∑ a : Fin (q * q), B.U a r₁ c₁ * star (B.U a x₁ y₁)) *
         (∑ b : Fin (q * q), B.U b r₂ c₂ * star (B.U b x₂ y₂)))
  · simp_rw [ueb_swap_identity]
    rw [Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single r₂]
      · rw [Finset.sum_eq_single c₁]
        · rw [Finset.sum_eq_single c₂]
          · simp only [↓reduceIte, and_self]; field_simp [hq0]
          · intro y₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ c₂) h
        · intro y₁ _ hne; exact Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      · intro x₂ _ hne; exact Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ r₂) h
    · intro x₁ _ hne; exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₁ _ =>
        Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ r₁) h
  · symm
    have hpull : ∑ a : Fin (q * q), ∑ b : Fin (q * q),
          ((q : ℂ) ^ 2)⁻¹ * (∑ x₁ : Fin q, ∑ x₂ : Fin q, ∑ y₁ : Fin q, ∑ y₂ : Fin q,
            A (x₁, x₂) (y₁, y₂) * (star (B.U a x₁ y₁) * star (B.U b x₂ y₂))) *
          (B.U a r₁ c₁ * B.U b r₂ c₂) =
        ((q : ℂ) ^ 2)⁻¹ * ∑ a : Fin (q * q), ∑ b : Fin (q * q),
          ∑ x₁ : Fin q, ∑ x₂ : Fin q, ∑ y₁ : Fin q, ∑ y₂ : Fin q,
            A (x₁, x₂) (y₁, y₂) *
              ((B.U a r₁ c₁ * star (B.U a x₁ y₁)) * (B.U b r₂ c₂ * star (B.U b x₂ y₂))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_assoc]; refine congr_arg (((q : ℂ) ^ 2)⁻¹ * ·) ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y₂ _ => by ring
    rw [hpull]; refine congr_arg (((q : ℂ) ^ 2)⁻¹ * ·) ?_
    trans ∑ x₁ : Fin q, ∑ x₂ : Fin q, ∑ y₁ : Fin q, ∑ y₂ : Fin q,
        ∑ a : Fin (q * q), ∑ b : Fin (q * q),
          A (x₁, x₂) (y₁, y₂) *
            ((B.U a r₁ c₁ * star (B.U a x₁ y₁)) * (B.U b r₂ c₂ * star (B.U b x₂ y₂)))
    · trans ∑ a : Fin (q * q), ∑ x₁ : Fin q, ∑ x₂ : Fin q, ∑ y₁ : Fin q, ∑ y₂ : Fin q,
          ∑ b : Fin (q * q), A (x₁, x₂) (y₁, y₂) *
            ((B.U a r₁ c₁ * star (B.U a x₁ y₁)) * (B.U b r₂ c₂ * star (B.U b x₂ y₂)))
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
        Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      symm
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]

/-- Trace of `E * twoSiteProj i j hij e ψ P` equals `q² * Tr((|ψ⟩⟨ψ|_{i,j} ⊗ E) * P)`. -/
lemma trace_mul_twoSiteProj {n q : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (ψ : Fin q × Fin q → ℂ) (P : Op (n + 2) q) (E : Op n q) :
    (E * twoSiteProj i j hij e ψ P).trace =
      ((q : ℂ) ^ 2) * (twoSiteLiftOp i j hij e (rankOne2 ψ) E * P).trace := by
  let eC := eCfg2 (q := q) i j hij e
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, twoSiteProj, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  have hR_comp : (∑ x : QConfig (n + 2) q, ∑ y : QConfig (n + 2) q,
        twoSiteLiftOp i j hij e (rankOne2 ψ) E x y * P y x) =
      ∑ p₂ : Fin q × Fin q, ∑ x : QConfig n q, ∑ p₁ : Fin q × Fin q, ∑ y : QConfig n q,
        twoSiteLiftOp i j hij e (rankOne2 ψ) E (eC (p₂, x)) (eC (p₁, y)) * P (eC (p₁, y)) (eC (p₂, x)) := by
    have houter : (∑ r : (Fin q × Fin q) × QConfig n q, ∑ y : QConfig (n + 2) q,
          twoSiteLiftOp i j hij e (rankOne2 ψ) E (eC r) y * P y (eC r)) =
        ∑ x : QConfig (n + 2) q, ∑ y : QConfig (n + 2) q,
          twoSiteLiftOp i j hij e (rankOne2 ψ) E x y * P y x :=
      Equiv.sum_comp eC (fun x : QConfig (n + 2) q =>
        (∑ y : QConfig (n + 2) q, twoSiteLiftOp i j hij e (rankOne2 ψ) E x y * P y x : ℂ))
    rw [← houter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun x _ => ?_
    have hinner : (∑ r : (Fin q × Fin q) × QConfig n q,
          twoSiteLiftOp i j hij e (rankOne2 ψ) E (eC (p₂, x)) (eC r) * P (eC r) (eC (p₂, x))) =
        ∑ y : QConfig (n + 2) q,
          twoSiteLiftOp i j hij e (rankOne2 ψ) E (eC (p₂, x)) y * P y (eC (p₂, x)) :=
      Equiv.sum_comp eC (fun y : QConfig (n + 2) q =>
        (twoSiteLiftOp i j hij e (rankOne2 ψ) E (eC (p₂, x)) y * P y (eC (p₂, x)) : ℂ))
    rw [← hinner, Fintype.sum_prod_type]
  rw [hR_comp]
  simp only [twoSiteLiftOp, rankOne2, Matrix.of_apply]
  have hL : ∑ x : QConfig n q, ∑ y : QConfig n q,
      E x y * ((q : ℂ) ^ 2 * ∑ p₁ : Fin q × Fin q, ∑ p₂ : Fin q × Fin q,
        star (ψ p₁) * ψ p₂ * P (eC (p₁, y)) (eC (p₂, x))) =
      (q : ℂ) ^ 2 * ∑ p₂ : Fin q × Fin q, ∑ x : QConfig n q, ∑ p₁ : Fin q × Fin q, ∑ y : QConfig n q,
        (ψ p₂ * star (ψ p₁) * E x y) * P (eC (p₁, y)) (eC (p₂, x)) := by
    symm
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun x _ => ?_
    trans ∑ y : QConfig n q, ∑ p₂ : Fin q × Fin q, ∑ p₁ : Fin q × Fin q,
        (q : ℂ) ^ 2 * ((ψ p₂ * star (ψ p₁) * E x y) * P (eC (p₁, y)) (eC (p₂, x)))
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
  have hLHS_eq : (∑ x : QConfig n q, ∑ y : QConfig n q,
      E x y * ((q : ℂ) ^ 2 * ∑ p₁ : Fin q × Fin q, ∑ p₂ : Fin q × Fin q,
        star (ψ p₁) * ψ p₂ * P (eCfg2 i j hij e (p₁, y)) (eCfg2 i j hij e (p₂, x)))) =
      ∑ x : QConfig n q, ∑ y : QConfig n q,
        E x y * ((q : ℂ) ^ 2 * ∑ p₁ : Fin q × Fin q, ∑ p₂ : Fin q × Fin q,
          star (ψ p₁) * ψ p₂ * P (eC (p₁, y)) (eC (p₂, x))) := rfl
  rw [hLHS_eq, hL]; refine congr_arg (((q : ℂ) ^ 2) * ·) ?_
  refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun y _ => ?_
  have h1 : (eC (p₂, x) i, eC (p₂, x) j) = p₂ := by
    rcases p₂ with ⟨a, b⟩; simp [eC, eCfg2, hij.symm]
  have h2 : (eC (p₁, y) i, eC (p₁, y) j) = p₁ := by
    rcases p₁ with ⟨a, b⟩; simp [eC, eCfg2, hij.symm]
  have h3 : (fun k => eC (p₂, x) (e k).1) = x := by
    funext k; have hm := Finset.mem_compl.mp (e k).2
    have h1' : (e k).1 ≠ i := fun h => hm (by simp [h])
    have h2' : (e k).1 ≠ j := fun h => hm (by simp [h])
    simp [eC, eCfg2, h1', h2']
  have h4 : (fun k => eC (p₁, y) (e k).1) = y := by
    funext k; have hm := Finset.mem_compl.mp (e k).2
    have h1' : (e k).1 ≠ i := fun h => hm (by simp [h])
    have h2' : (e k).1 ≠ j := fun h => hm (by simp [h])
    simp [eC, eCfg2, h1', h2']
  rw [h1, h2, h3, h4]

set_option maxHeartbeats 800000 in
/-- **Shared Two-Site Pure-Projection Lemma**: For any `((n + 2, K, d))_q` QMDS code `P` (`d ≥ 3`),
distinct sites `i, j`, and unit vector `|ψ⟩ ∈ S(ℂ^q ⊗ ℂ^q)`, the projected operator
`P_ψ = q² ⟨ψ|_{i,j} P |ψ⟩_{i,j}` is a rank-`K` Hermitian projector with
`B_0(P_ψ) = 1`, `B_1(P_ψ) = ... = B_{d - 3}(P_ψ) = 0`, `A_0(P_ψ) = 1`, and
`A_1(P_ψ) = ... = A_{m_C - 2}(P_ψ) = 0` (where `m_C = n + 2 - d + 1`). -/
lemma twoSiteProj_basic {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op (n + 2) q}
    (hP : IsQMDSCode (n + 2) q d B P) (hd : 3 ≤ d)
    (i j : Fin (n + 2)) (hij : i ≠ j)
    (e : Fin n ≃ {k : Fin (n + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (ψ : Fin q × Fin q → ℂ) (hψ : ∑ p : Fin q × Fin q, normSqC (ψ p) = 1) :
    let K := qmdsK (n + 2) q d
    let mC := qmdsMc (n + 2) d
    let Pψ := twoSiteProj i j hij e ψ P
    Pψᴴ = Pψ ∧ Pψ * Pψ = Pψ ∧ Pψ.trace = (K : ℂ) ∧
    SL_B B K Pψ 0 = 1 ∧ (∀ r, 1 ≤ r → r ≤ d - 3 → SL_B B K Pψ r = 0) ∧
    SL_A B K Pψ 0 = 1 ∧ (∀ r, 1 ≤ r → r ≤ mC - 2 → SL_A B K Pψ r = 0) := by
  intro K mC Pψ
  have hKpos : 0 < K := qmdsK_pos B.hq
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  have hq0C : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hψC : ∑ p : Fin q × Fin q, ψ p * star (ψ p) = 1 := by
    apply Complex.ext
    · rw [complex_re_sum, Complex.one_re]; exact hψ
    · simp only [Complex.one_im]
      have him : (∑ p : Fin q × Fin q, ψ p * star (ψ p)).im =
          ∑ p : Fin q × Fin q, (ψ p * star (ψ p)).im := by
        clear hψ; induction (Finset.univ : Finset (Fin q × Fin q)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp [ih]
      rw [him]; refine Finset.sum_eq_zero fun p _ => by simp [Complex.mul_im, mul_comm]
  have htr_r1 : (rankOne2 ψ).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag, rankOne2] using hψC
  let a0 : Fin (q * q) := ⟨0, by nlinarith [B.hq]⟩
  have htp0 : tensorPairOp B a0 a0 = 1 := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    dsimp [a0]
    simp only [tensorPairOp, Matrix.of_apply, B.U_zero, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : r₁ = c₁ <;> by_cases h2 : r₂ = c₂ <;> simp [h1, h2]
  have hP_r1_P : P * twoSiteLiftOp i j hij e (rankOne2 ψ) 1 * P = ((q : ℂ) ^ 2)⁻¹ • P := by
    rw [ueb_expand_pair B (rankOne2 ψ), twoSiteLiftOp_sum_left, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single a0]
    · rw [twoSiteLiftOp_sum_left, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single a0]
      · rw [twoSiteLiftOp_smul_left, htp0, Matrix.conjTranspose_one, Matrix.mul_one, htr_r1, mul_one]
        have h1 : twoSiteLiftOp i j hij e 1 (1 : Op n q) = 1 := by
          ext x y; simp only [twoSiteLiftOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [if_neg hxy]
            by_cases hpair : x i = y i ∧ x j = y j
            · rw [if_pos hpair, one_mul, if_neg]
              intro hfun; apply hxy; funext k
              by_cases hk1 : k = i
              · subst hk1; exact hpair.1
              · by_cases hk2 : k = j
                · subst hk2; exact hpair.2
                · have := congr_fun hfun (e.symm ⟨k, by simp [hk1, hk2]⟩); simpa using this
            · rw [if_neg hpair, zero_mul]
        rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.idem]
      · intro b _ hb
        rw [twoSiteLiftOp_smul_left, Matrix.mul_smul, Matrix.smul_mul]
        have h1 : twoSiteLiftOp i j hij e (tensorPairOp B a0 b) (1 : Op n q) =
            tensorOp B (insertBasisIdx2 i j hij e a0 b (fun _ => a0)) := by
          rw [← tensorOp_zero B, twoSiteLiftOp_tensorOp]
        have hwt := opWt_insertBasisIdx2 i j hij e a0 b (fun _ => a0)
        have hwt0 : opWt (fun (_ : Fin n) => a0) = 0 :=
          Finset.card_eq_zero.mpr (by ext k; simp [opSupp, a0])
        have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
        have hwt_eq : opWt (insertBasisIdx2 i j hij e a0 b (fun _ => a0)) = 1 := by
          simp [hwt0, a0, hb0] at hwt; exact hwt
        rw [h1, qmds_P_mul_E_mul_P_zero hP _ (by omega) (by omega), smul_zero]
      · intro h; exact absurd (Finset.mem_univ a0) h
    · intro a _ ha
      rw [twoSiteLiftOp_sum_left, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [twoSiteLiftOp_smul_left, Matrix.mul_smul, Matrix.smul_mul]
      have h1 : twoSiteLiftOp i j hij e (tensorPairOp B a b) (1 : Op n q) =
          tensorOp B (insertBasisIdx2 i j hij e a b (fun _ => a0)) := by
        rw [← tensorOp_zero B, twoSiteLiftOp_tensorOp]
      have hwt := opWt_insertBasisIdx2 i j hij e a b (fun _ => a0)
      have hwt0 : opWt (fun (_ : Fin n) => a0) = 0 :=
        Finset.card_eq_zero.mpr (by ext k; simp [opSupp, a0])
      have ha0 : a.1 ≠ 0 := fun h => ha (Fin.ext h)
      have hwt_lo : 1 ≤ opWt (insertBasisIdx2 i j hij e a b (fun _ => a0)) := by
        simp [hwt0, ha0] at hwt; split_ifs at hwt <;> omega
      have hwt_hi : opWt (insertBasisIdx2 i j hij e a b (fun _ => a0)) ≤ d - 1 := by
        simp [hwt0, ha0] at hwt; split_ifs at hwt <;> omega
      rw [h1, qmds_P_mul_E_mul_P_zero hP _ hwt_lo hwt_hi, smul_zero]
    · intro h; exact absurd (Finset.mem_univ a0) h
  have hP_r1E_P : ∀ γ : BasisIdx n q, 1 ≤ opWt γ → opWt γ ≤ d - 3 →
      P * twoSiteLiftOp i j hij e (rankOne2 ψ) (tensorOp B γ) * P = 0 := by
    intro γ h1 h2
    rw [ueb_expand_pair B (rankOne2 ψ), twoSiteLiftOp_sum_left, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [twoSiteLiftOp_sum_left, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [twoSiteLiftOp_smul_left, Matrix.mul_smul, Matrix.smul_mul, twoSiteLiftOp_tensorOp]
    have hwt := opWt_insertBasisIdx2 i j hij e a b γ
    have hlo : 1 ≤ opWt (insertBasisIdx2 i j hij e a b γ) := by split_ifs at hwt <;> omega
    have hhi : opWt (insertBasisIdx2 i j hij e a b γ) ≤ d - 1 := by split_ifs at hwt <;> omega
    rw [qmds_P_mul_E_mul_P_zero hP _ hlo hhi, smul_zero]
  have htr_r1E_P : ∀ γ : BasisIdx n q, 1 ≤ opWt γ → opWt γ ≤ mC - 2 →
      (twoSiteLiftOp i j hij e (rankOne2 ψ) (tensorOp B γ) * P).trace = 0 := by
    intro γ h1 h2
    rw [ueb_expand_pair B (rankOne2 ψ), twoSiteLiftOp_sum_left, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [twoSiteLiftOp_sum_left, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [twoSiteLiftOp_smul_left, Matrix.smul_mul, Matrix.trace_smul, twoSiteLiftOp_tensorOp]
    have hwt := opWt_insertBasisIdx2 i j hij e a b γ
    have hlo : 1 ≤ opWt (insertBasisIdx2 i j hij e a b γ) := by split_ifs at hwt <;> omega
    have hhi : opWt (insertBasisIdx2 i j hij e a b γ) ≤ qmdsMc (n + 2) d := by
      dsimp [mC] at h2; split_ifs at hwt <;> omega
    rw [qmds_trace_E_mul_P_zero hP _ hlo hhi, smul_zero]
  -- (a) Hermiticity of Pψ
  have hH : Pψᴴ = Pψ := by
    ext x y
    have hsq : star ((q : ℂ) ^ 2) = (q : ℂ) ^ 2 := by simp
    simp only [Matrix.conjTranspose_apply, Pψ, twoSiteProj, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, star_mul', hsq, star_sum, star_star]
    refine congr_arg (((q : ℂ) ^ 2) * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    have hPh := congr_fun (congr_fun hP.herm (eCfg2 i j hij e (p₁, x))) (eCfg2 i j hij e (p₂, y))
    simp only [Matrix.conjTranspose_apply] at hPh
    rw [hPh]; ring
  -- (b) Idempotence of Pψ from hP_r1_P!
  let eC := eCfg2 (q := q) i j hij e
  have hI : Pψ * Pψ = Pψ := by
    ext x y
    simp only [Matrix.mul_apply, Pψ, twoSiteProj, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hmat : ∀ p₁ p₄ : Fin q × Fin q,
        ∑ p₂ : Fin q × Fin q, ∑ p₃ : Fin q × Fin q, ∑ z : QConfig n q,
          ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z)) * P (eC (p₃, z)) (eC (p₄, y)) =
        ((q : ℂ) ^ 2)⁻¹ * P (eC (p₁, x)) (eC (p₄, y)) := by
      intro p₁ p₄
      have h1 := congr_fun (congr_fun hP_r1_P (eC (p₁, x))) (eC (p₄, y))
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1
      rw [← Equiv.sum_comp eC, Fintype.sum_prod_type] at h1
      have h1' : ∑ p₃ : Fin q × Fin q, ∑ z₂ : QConfig n q,
          (∑ p₂ : Fin q × Fin q, ∑ z₁ : QConfig n q,
            P (eC (p₁, x)) (eC (p₂, z₁)) *
              twoSiteLiftOp i j hij e (rankOne2 ψ) (1 : Op n q) (eC (p₂, z₁)) (eC (p₃, z₂))) *
          P (eC (p₃, z₂)) (eC (p₄, y)) = ((q : ℂ) ^ 2)⁻¹ * P (eC (p₁, x)) (eC (p₄, y)) := by
        rw [← h1]
        refine Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun z₂ _ => ?_
        congr 1
        exact ((Equiv.sum_comp eC (fun y => P (eC (p₁, x)) y *
          twoSiteLiftOp i j hij e (rankOne2 ψ) (1 : Op n q) y (eC (p₃, z₂)))).symm.trans
          (Fintype.sum_prod_type _)).symm
      rw [← h1']
      trans ∑ p₃ : Fin q × Fin q, ∑ z₂ : QConfig n q, ∑ p₂ : Fin q × Fin q, ∑ z₁ : QConfig n q,
          P (eC (p₁, x)) (eC (p₂, z₁)) *
            (ψ p₂ * star (ψ p₃) * if z₁ = z₂ then 1 else 0) * P (eC (p₃, z₂)) (eC (p₄, y))
      · symm
        trans ∑ p₃ : Fin q × Fin q, ∑ p₂ : Fin q × Fin q, ∑ z₂ : QConfig n q,
            ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z₂)) * P (eC (p₃, z₂)) (eC (p₄, y))
        · refine Finset.sum_congr rfl fun p₃ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_eq_single z₂]
          · simp only [↓reduceIte, mul_one]; ring
          · intro z₁ _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ z₂) h
        · exact Finset.sum_comm
      · symm
        refine Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun z₂ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z₁ _ => ?_
        have hSL : twoSiteLiftOp i j hij e (rankOne2 ψ) (1 : Op n q) (eC (p₂, z₁)) (eC (p₃, z₂)) =
            ψ p₂ * star (ψ p₃) * if z₁ = z₂ then 1 else 0 := by
          have hp2 : (eC (p₂, z₁) i, eC (p₂, z₁) j) = p₂ := by rcases p₂ with ⟨a, b⟩; simp [eC, eCfg2, hij.symm]
          have hp3 : (eC (p₃, z₂) i, eC (p₃, z₂) j) = p₃ := by rcases p₃ with ⟨a, b⟩; simp [eC, eCfg2, hij.symm]
          have hz1 : (fun k => eC (p₂, z₁) (e k).1) = z₁ := by
            funext k; have hm := Finset.mem_compl.mp (e k).2
            have h1' : (e k).1 ≠ i := fun h => hm (by simp [h])
            have h2' : (e k).1 ≠ j := fun h => hm (by simp [h])
            simp [eC, eCfg2, h1', h2']
          have hz2 : (fun k => eC (p₃, z₂) (e k).1) = z₂ := by
            funext k; have hm := Finset.mem_compl.mp (e k).2
            have h1' : (e k).1 ≠ i := fun h => hm (by simp [h])
            have h2' : (e k).1 ≠ j := fun h => hm (by simp [h])
            simp [eC, eCfg2, h1', h2']
          simp [twoSiteLiftOp, rankOne2, Matrix.one_apply, hp2, hp3, hz1, hz2]
        rw [hSL]
    calc ∑ z : QConfig n q,
          ((q : ℂ) ^ 2 * ∑ p₁ : Fin q × Fin q, ∑ p₂ : Fin q × Fin q, star (ψ p₁) * ψ p₂ * P (eC (p₁, x)) (eC (p₂, z))) *
          ((q : ℂ) ^ 2 * ∑ p₃ : Fin q × Fin q, ∑ p₄ : Fin q × Fin q, star (ψ p₃) * ψ p₄ * P (eC (p₃, z)) (eC (p₄, y)))
        = ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * ∑ p₁ : Fin q × Fin q, ∑ p₄ : Fin q × Fin q, star (ψ p₁) * ψ p₄ *
            ∑ p₂ : Fin q × Fin q, ∑ p₃ : Fin q × Fin q, ∑ z : QConfig n q,
              ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z)) * P (eC (p₃, z)) (eC (p₄, y)) := by
          trans ∑ z : QConfig n q, ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) *
              ∑ p₁ : Fin q × Fin q, ∑ p₄ : Fin q × Fin q, ∑ p₂ : Fin q × Fin q, ∑ p₃ : Fin q × Fin q,
                star (ψ p₁) * ψ p₄ * (ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z)) * P (eC (p₃, z)) (eC (p₄, y)))
          · refine Finset.sum_congr rfl fun z _ => ?_
            calc ((q : ℂ) ^ 2 * ∑ p₁, ∑ p₂, star (ψ p₁) * ψ p₂ * P (eC (p₁, x)) (eC (p₂, z))) *
                  ((q : ℂ) ^ 2 * ∑ p₃, ∑ p₄, star (ψ p₃) * ψ p₄ * P (eC (p₃, z)) (eC (p₄, y)))
                = ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) *
                  ((∑ p₁, ∑ p₂, star (ψ p₁) * ψ p₂ * P (eC (p₁, x)) (eC (p₂, z))) *
                   (∑ p₃, ∑ p₄, star (ψ p₃) * ψ p₄ * P (eC (p₃, z)) (eC (p₄, y)))) := by ring
              _ = _ := by
                refine congr_arg (((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * ·) ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₁ _ => ?_
                trans ∑ p₂, ∑ p₄, ∑ p₃,
                    star (ψ p₁) * ψ p₄ * (ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z)) * P (eC (p₃, z)) (eC (p₄, y)))
                · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₂ _ => ?_
                  rw [Finset.mul_sum, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun p₄ _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₃ _ => by ring
                · exact Finset.sum_comm
          · rw [← Finset.mul_sum]; refine congr_arg (((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * ·) ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₄ _ => ?_
            rw [Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₂ _ => ?_
            rw [Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₃ _ => by rw [Finset.mul_sum]
      _ = ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * ∑ p₁, ∑ p₄, star (ψ p₁) * ψ p₄ *
            (((q : ℂ) ^ 2)⁻¹ * P (eC (p₁, x)) (eC (p₄, y))) := by
          refine congr_arg (((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * ·) ?_
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₄ _ => by rw [hmat p₁ p₄]
      _ = (q : ℂ) ^ 2 * ∑ p₁, ∑ p₄, star (ψ p₁) * ψ p₄ * P (eC (p₁, x)) (eC (p₄, y)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p₄ _ => by field_simp [hq0C]
  -- (c) Trace of Pψ = K
  have hTr : Pψ.trace = (K : ℂ) := by
    have h1 := trace_mul_twoSiteProj i j hij e ψ P 1
    rw [Matrix.one_mul] at h1
    have h2 : (twoSiteLiftOp i j hij e (rankOne2 ψ) 1 * P).trace = ((q : ℂ) ^ 2)⁻¹ * (K : ℂ) := by
      calc (twoSiteLiftOp i j hij e (rankOne2 ψ) 1 * P).trace
          = (twoSiteLiftOp i j hij e (rankOne2 ψ) 1 * (P * P)).trace := by rw [hP.idem]
        _ = (P * twoSiteLiftOp i j hij e (rankOne2 ψ) 1 * P).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (((q : ℂ) ^ 2)⁻¹ • P).trace := by rw [hP_r1_P]
        _ = ((q : ℂ) ^ 2)⁻¹ * (K : ℂ) := by rw [Matrix.trace_smul, hP.trace_eq]; rfl
    rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hq0C), one_mul]
  -- (d) SL_B 0 = 1 and SL_A 0 = 1
  have hB0 : SL_B B K Pψ 0 = 1 := by
    simp only [SL_B]
    let γ0 : BasisIdx n q := fun _ => a0
    have hfilt : Finset.univ.filter (fun γ : BasisIdx n q => opWt γ = 0) = {γ0} := by
      ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        opWt, Finset.card_eq_zero]
      constructor
      · intro hemp; ext k
        have : k ∉ opSupp γ := hemp ▸ Finset.notMem_empty k
        simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
        exact this
      · rintro rfl; simp [opSupp, γ0, a0]
    rw [hfilt, Finset.sum_singleton, tensorOp_zero, Matrix.conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one, hI, hTr, Complex.natCast_re, inv_mul_cancel₀ hK0]
  have hA0 : SL_A B K Pψ 0 = 1 := SL_A_zero_of_proj B K hKpos Pψ hTr
  -- (e) SL_B r = 0 for 1 ≤ r ≤ d - 3
  have hBr0 : ∀ r, 1 ≤ r → r ≤ d - 3 → SL_B B K Pψ r = 0 := by
    intro r hr1 hr2
    simp only [SL_B]
    suffices hsum : ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opWt γ = r),
        (tensorOp B γ * Pψ * (tensorOp B γ)ᴴ * Pψ).trace.re = 0 by rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hwt : opWt γ = r := (Finset.mem_filter.mp hγ).2
    have hPψEPψ : Pψ * tensorOp B γ * Pψ = 0 := by
      ext x y
      simp only [Matrix.mul_apply, Pψ, twoSiteProj, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Matrix.zero_apply]
      have hinner : ∀ p₁ p₄ : Fin q × Fin q,
          ∑ z₁ : QConfig n q, ∑ z₂ : QConfig n q, ∑ p₂ : Fin q × Fin q, ∑ p₃ : Fin q × Fin q,
            ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z₁)) *
              tensorOp B γ z₁ z₂ * P (eC (p₃, z₂)) (eC (p₄, y)) = 0 := by
        intro p₁ p₄
        have h1 := congr_fun (congr_fun (hP_r1E_P γ (by omega) (by omega)) (eC (p₁, x))) (eC (p₄, y))
        simp only [Matrix.mul_apply, Matrix.zero_apply] at h1
        rw [← Equiv.sum_comp eC, Fintype.sum_prod_type] at h1
        have h1' : ∑ p₃ : Fin q × Fin q, ∑ z₂ : QConfig n q,
            (∑ p₂ : Fin q × Fin q, ∑ z₁ : QConfig n q,
              P (eC (p₁, x)) (eC (p₂, z₁)) *
                twoSiteLiftOp i j hij e (rankOne2 ψ) (tensorOp B γ) (eC (p₂, z₁)) (eC (p₃, z₂))) *
            P (eC (p₃, z₂)) (eC (p₄, y)) = 0 := by
          rw [← h1]
          refine Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun z₂ _ => ?_
          congr 1
          exact ((Equiv.sum_comp eC (fun y => P (eC (p₁, x)) y *
            twoSiteLiftOp i j hij e (rankOne2 ψ) (tensorOp B γ) y (eC (p₃, z₂)))).symm.trans
            (Fintype.sum_prod_type _)).symm
        rw [← h1']
        have hSL : ∀ (p₂ p₃ : Fin q × Fin q) (z₁ z₂ : QConfig n q),
            twoSiteLiftOp i j hij e (rankOne2 ψ) (tensorOp B γ) (eC (p₂, z₁)) (eC (p₃, z₂)) =
            ψ p₂ * star (ψ p₃) * tensorOp B γ z₁ z₂ := by
          intro p₂ p₃ z₁ z₂
          have hp2 : (eC (p₂, z₁) i, eC (p₂, z₁) j) = p₂ := by rcases p₂ with ⟨a, b⟩; simp [eC, eCfg2, hij.symm]
          have hp3 : (eC (p₃, z₂) i, eC (p₃, z₂) j) = p₃ := by rcases p₃ with ⟨a, b⟩; simp [eC, eCfg2, hij.symm]
          have hz1 : (fun k => eC (p₂, z₁) (e k).1) = z₁ := by
            funext k; have hm := Finset.mem_compl.mp (e k).2
            have h1' : (e k).1 ≠ i := fun h => hm (by simp [h])
            have h2' : (e k).1 ≠ j := fun h => hm (by simp [h])
            simp [eC, eCfg2, h1', h2']
          have hz2 : (fun k => eC (p₃, z₂) (e k).1) = z₂ := by
            funext k; have hm := Finset.mem_compl.mp (e k).2
            have h1' : (e k).1 ≠ i := fun h => hm (by simp [h])
            have h2' : (e k).1 ≠ j := fun h => hm (by simp [h])
            simp [eC, eCfg2, h1', h2']
          simp [twoSiteLiftOp, rankOne2, hp2, hp3, hz1, hz2]
        simp_rw [hSL]
        trans ∑ p₃, ∑ z₂, ∑ p₂, ∑ z₁,
            P (eC (p₁, x)) (eC (p₂, z₁)) * (ψ p₂ * star (ψ p₃) * tensorOp B γ z₁ z₂) * P (eC (p₃, z₂)) (eC (p₄, y))
        · rw [Finset.sum_comm]
          trans ∑ z₂, ∑ z₁, ∑ p₃, ∑ p₂,
              P (eC (p₁, x)) (eC (p₂, z₁)) * (ψ p₂ * star (ψ p₃) * tensorOp B γ z₁ z₂) * P (eC (p₃, z₂)) (eC (p₄, y))
          · refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₂ _ => by ring
          · trans ∑ z₂, ∑ p₃, ∑ p₂, ∑ z₁,
                P (eC (p₁, x)) (eC (p₂, z₁)) * (ψ p₂ * star (ψ p₃) * tensorOp B γ z₁ z₂) * P (eC (p₃, z₂)) (eC (p₄, y))
            · refine Finset.sum_congr rfl fun z₂ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₃ _ => Finset.sum_comm
            · exact Finset.sum_comm
        · symm
          refine Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₂ _ => by rw [Finset.sum_mul]
      have hLHS : ∑ z₂ : QConfig n q,
          (∑ z₁ : QConfig n q,
            ((q : ℂ) ^ 2 * ∑ p₁, ∑ p₂, star (ψ p₁) * ψ p₂ * P (eC (p₁, x)) (eC (p₂, z₁))) *
            tensorOp B γ z₁ z₂) *
          ((q : ℂ) ^ 2 * ∑ p₃, ∑ p₄, star (ψ p₃) * ψ p₄ * P (eC (p₃, z₂)) (eC (p₄, y))) =
          ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * ∑ p₁, ∑ p₄, star (ψ p₁) * ψ p₄ *
            ∑ z₁ : QConfig n q, ∑ z₂ : QConfig n q, ∑ p₂, ∑ p₃,
              ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z₁)) *
                tensorOp B γ z₁ z₂ * P (eC (p₃, z₂)) (eC (p₄, y)) := by
        trans ∑ z₂ : QConfig n q, ∑ z₁ : QConfig n q, ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) *
            ∑ p₁, ∑ p₄, ∑ p₂, ∑ p₃,
              star (ψ p₁) * ψ p₄ *
                (ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z₁)) *
                  tensorOp B γ z₁ z₂ * P (eC (p₃, z₂)) (eC (p₄, y)))
        · refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z₁ _ => ?_
          calc ((q : ℂ) ^ 2 * ∑ p₁, ∑ p₂, star (ψ p₁) * ψ p₂ * P (eC (p₁, x)) (eC (p₂, z₁))) *
                tensorOp B γ z₁ z₂ *
                ((q : ℂ) ^ 2 * ∑ p₃, ∑ p₄, star (ψ p₃) * ψ p₄ * P (eC (p₃, z₂)) (eC (p₄, y)))
              = ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * (tensorOp B γ z₁ z₂ *
                  ((∑ p₁, ∑ p₂, star (ψ p₁) * ψ p₂ * P (eC (p₁, x)) (eC (p₂, z₁))) *
                   (∑ p₃, ∑ p₄, star (ψ p₃) * ψ p₄ * P (eC (p₃, z₂)) (eC (p₄, y))))) := by ring
            _ = _ := by
              refine congr_arg (((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * ·) ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p₁ _ => ?_
              trans ∑ p₂, ∑ p₄, ∑ p₃,
                  star (ψ p₁) * ψ p₄ *
                    (ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z₁)) *
                      tensorOp B γ z₁ z₂ * P (eC (p₃, z₂)) (eC (p₄, y)))
              · rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p₂ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
                refine Finset.sum_congr rfl fun p₄ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p₃ _ => by ring
              · exact Finset.sum_comm
        · rw [Finset.sum_comm]
          have hpull : ∀ f : QConfig n q → QConfig n q → ℂ,
              (∑ z₁, ∑ z₂, ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * f z₁ z₂) =
              ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * ∑ z₁, ∑ z₂, f z₁ z₂ := fun f => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₁ _ => by rw [Finset.mul_sum]
          rw [hpull]
          refine congr_arg (((q : ℂ) ^ 2 * (q : ℂ) ^ 2) * ·) ?_
          trans ∑ z₁ : QConfig n q, ∑ p₁, ∑ p₄, ∑ z₂ : QConfig n q, ∑ p₂, ∑ p₃,
              star (ψ p₁) * ψ p₄ *
                (ψ p₂ * star (ψ p₃) * P (eC (p₁, x)) (eC (p₂, z₁)) *
                  tensorOp B γ z₁ z₂ * P (eC (p₃, z₂)) (eC (p₄, y)))
          · refine Finset.sum_congr rfl fun z₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₄ _ => ?_
            simp_rw [← Finset.mul_sum]
      rw [hLHS]; simp_rw [hinner, mul_zero, Finset.sum_const_zero, mul_zero]
    rw [trace_EPEhP_eq_normSq hH hI, hPψEPψ, Matrix.conjTranspose_zero, Matrix.zero_mul,
        Matrix.trace_zero, Complex.zero_re]
  -- (f) SL_A r = 0 for 1 ≤ r ≤ mC - 2
  have hAr0 : ∀ r, 1 ≤ r → r ≤ mC - 2 → SL_A B K Pψ r = 0 := by
    intro r hr1 hr2
    simp only [SL_A]
    suffices hsum : ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx n q => opWt γ = r),
        normSqC (tensorOp B γ * Pψ).trace = 0 by rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hwt : opWt γ = r := (Finset.mem_filter.mp hγ).2
    rw [trace_mul_twoSiteProj, htr_r1E_P γ (by omega) (by omega), mul_zero, normSqC_eq_zero_iff]
  exact ⟨hH, hI, hTr, hB0, hBr0, hA0, hAr0⟩

/-- Maximally entangled (Bell) state `|Φ_U⟩ = q^{-1/2} ∑_{a,b} U_{b,a} |a, b⟩` on `ℂ^q ⊗ ℂ^q`. -/
noncomputable def bellState {q : ℕ} (U : Matrix (Fin q) (Fin q) ℂ) : Fin q × Fin q → ℂ :=
  fun p => ((Real.sqrt q : ℝ) : ℂ)⁻¹ * U p.2 p.1

lemma bellState_normSq {q : ℕ} (hq : 1 ≤ q) (U : Matrix (Fin q) (Fin q) ℂ) (hU : Uᴴ * U = 1) :
    ∑ p : Fin q × Fin q, normSqC (bellState U p) = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hsq : ((Real.sqrt q : ℝ) : ℂ)⁻¹ * star (((Real.sqrt q : ℝ) : ℂ)⁻¹) = (q : ℂ)⁻¹ := by
    have h1 : star (((Real.sqrt q : ℝ) : ℂ)⁻¹) = ((Real.sqrt q : ℝ) : ℂ)⁻¹ := by simp
    rw [h1, ← mul_inv]
    have h2 : (Real.sqrt q : ℝ) * (Real.sqrt q : ℝ) = (q : ℝ) := Real.mul_self_sqrt (by positivity)
    exact congr_arg Inv.inv (by exact_mod_cast h2)
  have hsumC : ∑ p : Fin q × Fin q, bellState U p * star (bellState U p) = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ a : Fin q, ∑ b : Fin q, bellState U (a, b) * star (bellState U (a, b)) =
        (q : ℂ)⁻¹ * (Uᴴ * U).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.mul_sum, bellState, star_mul']
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      calc ((Real.sqrt q : ℝ) : ℂ)⁻¹ * U b a * (star (((Real.sqrt q : ℝ) : ℂ)⁻¹) * star (U b a))
          = (((Real.sqrt q : ℝ) : ℂ)⁻¹ * star (((Real.sqrt q : ℝ) : ℂ)⁻¹)) * (star (U b a) * U b a) := by ring
        _ = (q : ℂ)⁻¹ * (star (U b a) * U b a) := by rw [hsq]
    rw [h1, hU, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ (by exact_mod_cast hq0)]
  have hre := congr_arg Complex.re hsumC
  rw [complex_re_sum, Complex.one_re] at hre
  exact hre

/-- Matrix element `Tr((|Φ_U⟩⟨Φ_U|) * (M ⊗ N)) = q⁻¹ * Tr(Uᴴ * N * U * Mᵀ)`! -/
lemma trace_rankOne2_bellState {q : ℕ} (hq : 1 ≤ q) (U : Matrix (Fin q) (Fin q) ℂ)
    (M N : Matrix (Fin q) (Fin q) ℂ) :
    (rankOne2 (bellState U) * Matrix.of fun p₁ p₂ : Fin q × Fin q => M p₁.1 p₂.1 * N p₁.2 p₂.2).trace =
      (q : ℂ)⁻¹ * (Uᴴ * N * U * Mᵀ).trace := by
  have hsq : ((Real.sqrt q : ℝ) : ℂ)⁻¹ * star (((Real.sqrt q : ℝ) : ℂ)⁻¹) = (q : ℂ)⁻¹ := by
    have h1 : star (((Real.sqrt q : ℝ) : ℂ)⁻¹) = ((Real.sqrt q : ℝ) : ℂ)⁻¹ := by simp
    rw [h1, ← mul_inv]
    have h2 : (Real.sqrt q : ℝ) * (Real.sqrt q : ℝ) = (q : ℝ) := Real.mul_self_sqrt (by positivity)
    exact congr_arg Inv.inv (by exact_mod_cast h2)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, rankOne2, bellState, Matrix.of_apply, star_mul']
  simp_rw [Fintype.sum_prod_type]
  -- Expand RHS: q⁻¹ * ∑ a, ∑ c, ∑ d, ∑ b, star (U b a) * N b d * U d c * M a c
  have hR : (q : ℂ)⁻¹ * ∑ a : Fin q, ∑ c : Fin q,
      (∑ d : Fin q, (∑ b : Fin q, star (U b a) * N b d) * U d c) * M a c =
      ∑ c : Fin q, ∑ d : Fin q, ∑ a : Fin q, ∑ b : Fin q,
        ((Real.sqrt q : ℝ) : ℂ)⁻¹ * U d c * (star (((Real.sqrt q : ℝ) : ℂ)⁻¹) * star (U b a)) *
          (M a c * N b d) := by
    rw [Finset.mul_sum]
    trans ∑ a : Fin q, ∑ c : Fin q, ∑ d : Fin q, ∑ b : Fin q,
        ((Real.sqrt q : ℝ) : ℂ)⁻¹ * U d c * (star (((Real.sqrt q : ℝ) : ℂ)⁻¹) * star (U b a)) *
          (M a c * N b d)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      calc (q : ℂ)⁻¹ * (star (U b a) * N b d * U d c * M a c)
          = (((Real.sqrt q : ℝ) : ℂ)⁻¹ * star (((Real.sqrt q : ℝ) : ℂ)⁻¹)) *
              (star (U b a) * N b d * U d c * M a c) := by rw [hsq]
        _ = _ := by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.sum_comm
  exact hR.symm

/-- **Theorem 2(c) (Eq. (17), Universal Two-Site Bell-State Rigidity at `d = 4, n = Q + 2`)**:
For any `((Q + 2, q^{Q - 4}, 4))_q` QMDS code `P` (`Q = q^2 ≥ 4`), any two distinct sites
`{i, j}`, and any maximally entangled state `|Φ_U⟩` (`Uᴴ U = I_q`), the projected operator
`P_{Φ_U} = q² ⟨Φ_U|_{i,j} P |Φ_U⟩_{i,j}` is a rank-`q^{Q-4}` Hermitian projector with
`A_0 = 1, A_1 = ... = A_{Q-3} = 0, B_0 = 1, B_1 = 0`, `A_{Q-1}(P_{Φ_U}) = 0` (proved directly
from `qmds_boundary_A_Q_plus_one` and the vanishing weight-1 Bell marginals), and hence
`A_{Q-2}(P_{Φ_U}) = B_2(P_{Φ_U}) = Q(Q - 1)/2`, `A_{Q-1}(P_{Φ_U}) = 0`, and
`A_Q(P_{Φ_U}) = (Q - 1)(Q + 2)/2`! -/
theorem two_site_bell_rigidity_eq {q : ℕ} {B : UnitaryErrorBasis q}
    {P : Op (q * q + 2) q} (hP : IsQMDSCode (q * q + 2) q 4 B P)
    (i j : Fin (q * q + 2)) (hij : i ≠ j)
    (e : Fin (q * q) ≃ {k : Fin (q * q + 2) // k ∈ ({i, j} : Finset _)ᶜ})
    (U : Matrix (Fin q) (Fin q) ℂ) (hU : Uᴴ * U = 1) :
    let Q := q * q
    let K := qmdsK (q * q + 2) q 4
    let PΦ := twoSiteProj i j hij e (bellState U) P
    PΦᴴ = PΦ ∧ PΦ * PΦ = PΦ ∧ PΦ.trace = (K : ℂ) ∧
    SL_A B K PΦ 0 = 1 ∧ (∀ r, 1 ≤ r → r ≤ Q - 3 → SL_A B K PΦ r = 0) ∧
    SL_B B K PΦ 0 = 1 ∧ SL_B B K PΦ 1 = 0 ∧
    SL_A B K PΦ (Q - 2) = (Q : ℝ) * ((Q : ℝ) - 1) / 2 ∧
    SL_B B K PΦ 2 = (Q : ℝ) * ((Q : ℝ) - 1) / 2 ∧
    SL_A B K PΦ (Q - 1) = 0 ∧
    SL_A B K PΦ Q = ((Q : ℝ) - 1) * ((Q : ℝ) + 2) / 2 := by
  intro Q K PΦ
  have hQ4 : 4 ≤ Q := by have := B.hq; dsimp [Q]; nlinarith
  have hKpos : 0 < K := qmdsK_pos B.hq
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  have hQ0 : (Q : ℝ) ≠ 0 := by dsimp [Q]; positivity
  have hnorm : ∑ p : Fin q × Fin q, normSqC (bellState U p) = 1 :=
    bellState_normSq (by have := B.hq; omega) U hU
  obtain ⟨hH, hI, hTr, hB0, hBr0, hA0, hAr0⟩ := twoSiteProj_basic hP (by omega) i j hij e (bellState U) hnorm
  have hmc_eq : qmdsMc (q * q + 2) 4 = Q - 1 := by dsimp [qmdsMc, Q]; omega
  have hB1 : SL_B B K PΦ 1 = 0 := hBr0 1 le_rfl (by omega)
  have hAr0' : ∀ r, 1 ≤ r → r ≤ Q - 3 → SL_A B K PΦ r = 0 := fun r h1 h2 =>
    hAr0 r h1 (by rw [hmc_eq]; omega)
  -- Step 1: Prove SL_A B K PΦ (Q - 1) = 0 directly from qmds_boundary_A_Q_plus_one!
  have hAQm1 : SL_A B K PΦ (Q - 1) = 0 := by
    simp only [SL_A]
    suffices hsum : ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx Q q => opWt γ = Q - 1),
        normSqC (tensorOp B γ * PΦ).trace = 0 by rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hwtγ : opWt γ = Q - 1 := (Finset.mem_filter.mp hγ).2
    rw [trace_mul_twoSiteProj, ueb_expand_pair B (rankOne2 (bellState U)),
        twoSiteLiftOp_sum_left, Finset.sum_mul, Matrix.trace_sum]
    suffices hzero : ∑ a : Fin (q * q),
        (twoSiteLiftOp i j hij e
          (∑ b : Fin (q * q), (((q : ℂ) ^ 2)⁻¹ * (rankOne2 (bellState U) * (tensorPairOp B a b)ᴴ).trace) •
            tensorPairOp B a b) (tensorOp B γ) * P).trace = 0 by
      rw [hzero, mul_zero, normSqC_eq_zero_iff]
    have htr_U_zero : ∀ a : Fin (q * q), a.1 ≠ 0 → (B.U a)ᴴ.trace = 0 := by
      intro a ha
      have h0 : a ≠ ⟨0, by nlinarith [B.hq]⟩ := fun h => ha (congr_arg Fin.val h)
      have horth := B.ortho ⟨0, by nlinarith [B.hq]⟩ a
      rw [B.U_zero, Matrix.conjTranspose_one, Matrix.one_mul, if_neg (Ne.symm h0)] at horth
      have hst := congr_arg star horth
      simpa [Matrix.trace_conjTranspose] using hst
    have hA_Qp1 := (qmds_boundary_A_Q_plus_one (d := 4) (by omega) hP).2
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [twoSiteLiftOp_sum_left, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [twoSiteLiftOp_smul_left, Matrix.smul_mul, Matrix.trace_smul, twoSiteLiftOp_tensorOp]
    by_cases ha : a.1 = 0
    · by_cases hb : b.1 = 0
      · -- (0, 0): weight is Q - 1 = m_C, killed by qmds_trace_E_mul_P_zero!
        have hwt := opWt_insertBasisIdx2 i j hij e a b γ
        rw [qmds_trace_E_mul_P_zero hP _ (by simp [ha, hb, hwtγ] at hwt; omega)
            (by rw [hmc_eq]; simp [ha, hb, hwtγ] at hwt; omega), smul_zero]
      · -- (0, b ≠ 0): Bell weight-1 trace vanishes!
        have ha0 : a = ⟨0, by nlinarith [B.hq]⟩ := Fin.ext ha
        have htp : (tensorPairOp B a b)ᴴ = Matrix.of fun p₁ p₂ : Fin q × Fin q =>
            (1 : Matrix (Fin q) (Fin q) ℂ) p₁.1 p₂.1 * (B.U b)ᴴ p₁.2 p₂.2 := by
          ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
          by_cases hrc : r₁ = c₁ <;>
            simp [tensorPairOp, ha0, B.U_zero, Matrix.conjTranspose_apply, Matrix.one_apply, hrc, eq_comm]
        have hUUh : U * Uᴴ = 1 := mat_mul_eq_one_comm (A := Uᴴ) (B := U) hU
        have htrB : (Uᴴ * (B.U b)ᴴ * U).trace = 0 := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUh, Matrix.one_mul, htr_U_zero b hb]
        have hclean : (rankOne2 (bellState U) * (tensorPairOp B a b)ᴴ).trace = 0 := by
          rw [htp, trace_rankOne2_bellState (by have := B.hq; omega) U 1 (B.U b)ᴴ,
              Matrix.transpose_one, Matrix.mul_one, htrB, mul_zero]
        rw [hclean, mul_zero, zero_smul]
    · by_cases hb : b.1 = 0
      · -- (a ≠ 0, 0): Bell weight-1 trace vanishes!
        have hb0 : b = ⟨0, by nlinarith [B.hq]⟩ := Fin.ext hb
        have htp : (tensorPairOp B a b)ᴴ = Matrix.of fun p₁ p₂ : Fin q × Fin q =>
            (B.U a)ᴴ p₁.1 p₂.1 * (1 : Matrix (Fin q) (Fin q) ℂ) p₁.2 p₂.2 := by
          ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
          by_cases hrc : r₂ = c₂ <;>
            simp [tensorPairOp, hb0, B.U_zero, Matrix.conjTranspose_apply, Matrix.one_apply, hrc, eq_comm]
        have hclean : (rankOne2 (bellState U) * (tensorPairOp B a b)ᴴ).trace = 0 := by
          rw [htp, trace_rankOne2_bellState (by have := B.hq; omega) U (B.U a)ᴴ 1,
              Matrix.mul_one, hU, Matrix.one_mul, Matrix.trace_transpose, htr_U_zero a ha, mul_zero]
        rw [hclean, mul_zero, zero_smul]
      · -- (a ≠ 0, b ≠ 0): weight is (Q - 1) + 2 = Q + 1, killed by qmds_boundary_A_Q_plus_one!
        have hwt := opWt_insertBasisIdx2 i j hij e a b γ
        have hwt_eq : opWt (insertBasisIdx2 i j hij e a b γ) = q * q + 1 := by
          simp [ha, hb, hwtγ, Q] at hwt; omega
        rw [hA_Qp1 _ hwt_eq, smul_zero]
  -- Step 2: Apply quantum_macwilliams at s = Q - 1, Q - 2, Q to determine A_{Q-2}, B_2, A_Q!
  have hK_eq : (K : ℝ) = (q : ℝ) ^ (Q - 4) := by
    simp only [K, qmdsK, Q, Nat.cast_pow]; congr 1
  have hQ_eq : (Q : ℝ) = (q : ℝ) ^ 2 := by dsimp [Q]; push_cast; ring
  -- MacWilliams at s = Q - 1:
  have hmw_Qm1 := quantum_macwilliams B K hKpos PΦ hH (Q - 1) (by omega)
  have hL_Qm1 : ∑ r ∈ Finset.range (Q - (Q - 1) + 1), ((Q - r).choose (Q - 1) : ℝ) * SL_B B K PΦ r = (Q : ℝ) := by
    have h1 : Q - (Q - 1) + 1 = 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
    have hB0' : SL_B B K PΦ 0 = 1 := hB0
    rw [hB0', hB1, Nat.sub_zero, ← Nat.choose_symm (by omega : Q - 1 ≤ Q),
        show Q - (Q - 1) = 1 by omega, Nat.choose_one_right]
    ring
  have hR_Qm1 : ∑ r ∈ Finset.range ((Q - 1) + 1), ((Q - r).choose (Q - (Q - 1)) : ℝ) * SL_A B K PΦ r =
      (Q : ℝ) + 2 * SL_A B K PΦ (Q - 2) := by
    have h1 : Q - (Q - 1) = 1 := by omega
    have h2 : (Q - 1) + 1 = (Q - 2) + 1 + 1 := by omega
    rw [h1, h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hprev : ∑ r ∈ Finset.range (Q - 2), ((Q - r).choose 1 : ℝ) * SL_A B K PΦ r = (Q : ℝ) := by
      rw [Finset.sum_eq_single 0]
      · have hA0' : SL_A B K PΦ 0 = 1 := hA0; simp [hA0']
      · intro r hr hr0; rw [Finset.mem_range] at hr
        rw [hAr0' r (by omega) (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hprev, show (Q - 2) + 1 = Q - 1 by omega, hAQm1, show Q - (Q - 2) = 2 by omega]
    simp [Nat.choose_one_right]
  have hfac_Qm1 : (K : ℝ) * (q : ℝ) ^ (Q : ℤ) / (q : ℝ) ^ (2 * (Q - 1)) = (Q : ℝ)⁻¹ := by
    rw [hK_eq, hQ_eq, zpow_natCast, ← pow_add]
    have hexp : 2 * (Q - 1) = (Q - 4 + Q) + 2 := by omega
    rw [hexp, pow_add]; field_simp [hq0, pow_ne_zero _ hq0]; rw [← pow_add, ← pow_add]
  rw [hL_Qm1, hR_Qm1, hfac_Qm1] at hmw_Qm1
  have hAQm2 : SL_A B K PΦ (Q - 2) = (Q : ℝ) * ((Q : ℝ) - 1) / 2 := by
    have := congr_arg ((Q : ℝ) * ·) hmw_Qm1
    field_simp [hQ0] at this; linarith
  -- MacWilliams at s = Q - 2:
  have hmw_Qm2 := quantum_macwilliams B K hKpos PΦ hH (Q - 2) (by omega)
  have hL_Qm2 : ∑ r ∈ Finset.range (Q - (Q - 2) + 1), ((Q - r).choose (Q - 2) : ℝ) * SL_B B K PΦ r =
      (Q.choose 2 : ℝ) + SL_B B K PΦ 2 := by
    have h1 : Q - (Q - 2) + 1 = 3 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hB0' : SL_B B K PΦ 0 = 1 := hB0
    rw [hB0', hB1, Nat.sub_zero, ← Nat.choose_symm (by omega : Q - 2 ≤ Q),
        show Q - (Q - 2) = 2 by omega, Nat.choose_self]
    ring
  have hR_Qm2 : ∑ r ∈ Finset.range ((Q - 2) + 1), ((Q - r).choose (Q - (Q - 2)) : ℝ) * SL_A B K PΦ r =
      (Q.choose 2 : ℝ) + SL_A B K PΦ (Q - 2) := by
    rw [Finset.sum_range_succ, show Q - (Q - 2) = 2 by omega, Nat.choose_self]
    have hprev : ∑ r ∈ Finset.range (Q - 2), ((Q - r).choose 2 : ℝ) * SL_A B K PΦ r = (Q.choose 2 : ℝ) := by
      rw [Finset.sum_eq_single 0]
      · have hA0' : SL_A B K PΦ 0 = 1 := hA0; simp [hA0']
      · intro r hr hr0; rw [Finset.mem_range] at hr
        rw [hAr0' r (by omega) (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hprev]; simp
  have hfac_Qm2 : (K : ℝ) * (q : ℝ) ^ (Q : ℤ) / (q : ℝ) ^ (2 * (Q - 2)) = 1 := by
    rw [hK_eq, zpow_natCast, ← pow_add, show Q - 4 + Q = 2 * (Q - 2) by omega]
    exact div_self (pow_ne_zero _ hq0)
  rw [hL_Qm2, hR_Qm2, hfac_Qm2, one_mul] at hmw_Qm2
  have hB2 : SL_B B K PΦ 2 = (Q : ℝ) * ((Q : ℝ) - 1) / 2 := by linarith
  -- MacWilliams at s = Q:
  have hmw_Q := quantum_macwilliams B K hKpos PΦ hH Q le_rfl
  have hL_Q : ∑ r ∈ Finset.range (Q - Q + 1), ((Q - r).choose Q : ℝ) * SL_B B K PΦ r = 1 := by
    have hB0' : SL_B B K PΦ 0 = 1 := hB0; simp [hB0']
  have hR_Q : ∑ r ∈ Finset.range (Q + 1), ((Q - r).choose (Q - Q) : ℝ) * SL_A B K PΦ r =
      1 + SL_A B K PΦ (Q - 2) + SL_A B K PΦ Q := by
    have h1 : Q + 1 = (Q - 2) + 1 + 1 + 1 := by omega
    rw [Nat.sub_self, h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hprev : ∑ r ∈ Finset.range (Q - 2), ((Q - r).choose 0 : ℝ) * SL_A B K PΦ r = 1 := by
      rw [Finset.sum_eq_single 0]
      · have hA0' : SL_A B K PΦ 0 = 1 := hA0; simp [hA0']
      · intro r hr hr0; rw [Finset.mem_range] at hr
        rw [hAr0' r (by omega) (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hprev, show (Q - 2) + 1 = Q - 1 by omega, show (Q - 2) + 2 = Q by omega, hAQm1]
    simp
  have hfac_Q : (K : ℝ) * (q : ℝ) ^ (Q : ℤ) / (q : ℝ) ^ (2 * Q) = ((Q : ℝ) ^ 2)⁻¹ := by
    rw [hK_eq, hQ_eq, zpow_natCast, ← pow_add]
    have hexp : 2 * Q = (Q - 4 + Q) + 4 := by omega
    rw [hexp, pow_add]; field_simp [hq0, pow_ne_zero _ hq0]; ring
  rw [hL_Q, hR_Q, hfac_Q] at hmw_Q
  have hAQ : SL_A B K PΦ Q = ((Q : ℝ) - 1) * ((Q : ℝ) + 2) / 2 := by
    have := congr_arg ((Q : ℝ) ^ 2 * ·) hmw_Q
    field_simp [hQ0] at this; linarith
  exact ⟨hH, hI, hTr, hA0, hAr0', hB0, hB1, hAQm2, hB2, hAQm1, hAQ⟩

/-- A finite unitary 2-design ensemble `{(w_α, U_α)}` on `U(q)` (exact Weingarten 2-design
covariance on traceless `q × q` matrices). -/
def IsUnitary2Design (q : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (U : ι → Matrix (Fin q) (Fin q) ℂ) : Prop :=
  (∀ α, 0 ≤ w α) ∧
  (∑ α, w α = 1) ∧
  (∀ α, (U α)ᴴ * U α = 1) ∧
  (∀ (A B C D : Matrix (Fin q) (Fin q) ℂ),
    A.trace = 0 → B.trace = 0 → C.trace = 0 → D.trace = 0 →
    ∑ α : ι, (w α : ℂ) * ((U α)ᴴ * A * U α * B).trace * star (((U α)ᴴ * C * U α * D).trace) =
      ((q : ℂ) ^ 2 - 1)⁻¹ * (A * Cᴴ).trace * (B * Dᴴ).trace)

private lemma q3_twosite_wt6_expand {B : UnitaryErrorBasis 3} {P : Op 11 3}
    (hP : IsQMDSCode 11 3 5 B P) (i j : Fin 11) (hij : i ≠ j)
    (e : Fin 9 ≃ {k : Fin 11 // k ∈ ({i, j} : Finset _)ᶜ})
    (φ : Fin 3 × Fin 3 → ℂ) (γ : BasisIdx 9 3) (hwtγ : opWt γ = 6) :
    (tensorOp B γ * twoSiteProj i j hij e φ P).trace =
    ∑ a ∈ Finset.univ.filter (fun a : Fin 9 => a.1 ≠ 0),
      ∑ b ∈ Finset.univ.filter (fun b : Fin 9 => b.1 ≠ 0),
        (rankOne2 φ * (tensorPairOp B a b)ᴴ).trace *
          (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace := by
  have hmc7 : qmdsMc 11 5 = 7 := by decide
  conv_lhs =>
    rw [trace_mul_twoSiteProj, ueb_expand_pair B (rankOne2 φ), twoSiteLiftOp_sum_left,
        Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin 9 => a.1 ≠ 0)]
  have hkill_a : ∀ a : Fin 9, a.1 = 0 →
      (((3 : ℕ) : ℂ) ^ 2) * (twoSiteLiftOp i j hij e
        (∑ b : Fin 9, ((((3 : ℕ) : ℂ) ^ 2)⁻¹ * (rankOne2 φ * (tensorPairOp B a b)ᴴ).trace) • tensorPairOp B a b)
        (tensorOp B γ) * P).trace = 0 := by
    intro a ha
    rw [twoSiteLiftOp_sum_left, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [twoSiteLiftOp_smul_left, Matrix.smul_mul, Matrix.trace_smul, twoSiteLiftOp_tensorOp]
    have hwt := opWt_insertBasisIdx2 i j hij e a b γ
    rw [qmds_trace_E_mul_P_zero hP _ (by simp [ha, hwtγ] at hwt; split_ifs at hwt <;> omega)
        (by rw [hmc7]; simp [ha, hwtγ] at hwt; split_ifs at hwt <;> omega), smul_zero, mul_zero]
  have h0a : ∑ a ∈ Finset.univ.filter (fun a : Fin 9 => ¬a.1 ≠ 0),
      (((3 : ℕ) : ℂ) ^ 2) * (twoSiteLiftOp i j hij e
        (∑ b : Fin 9, ((((3 : ℕ) : ℂ) ^ 2)⁻¹ * (rankOne2 φ * (tensorPairOp B a b)ᴴ).trace) • tensorPairOp B a b)
        (tensorOp B γ) * P).trace = 0 :=
    Finset.sum_eq_zero fun a ha => hkill_a a (not_not.mp (Finset.mem_filter.mp ha).2)
  rw [h0a, add_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha0 : a.1 ≠ 0 := (Finset.mem_filter.mp ha).2
  rw [twoSiteLiftOp_sum_left, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin 9 => b.1 ≠ 0)]
  have h0b : ∑ b ∈ Finset.univ.filter (fun b : Fin 9 => ¬b.1 ≠ 0),
      (((3 : ℕ) : ℂ) ^ 2) * (twoSiteLiftOp i j hij e
        (((((3 : ℕ) : ℂ) ^ 2)⁻¹ * (rankOne2 φ * (tensorPairOp B a b)ᴴ).trace) • tensorPairOp B a b)
        (tensorOp B γ) * P).trace = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb0 : b.1 = 0 := not_not.mp (Finset.mem_filter.mp hb).2
    rw [twoSiteLiftOp_smul_left, Matrix.smul_mul, Matrix.trace_smul, twoSiteLiftOp_tensorOp]
    have hwt := opWt_insertBasisIdx2 i j hij e a b γ
    rw [qmds_trace_E_mul_P_zero hP _ (by simp [ha0, hb0, hwtγ] at hwt; omega)
        (by rw [hmc7]; simp [ha0, hb0, hwtγ] at hwt; omega), smul_zero, mul_zero]
  rw [h0b, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [twoSiteLiftOp_smul_left, Matrix.smul_mul, Matrix.trace_smul, twoSiteLiftOp_tensorOp, smul_eq_mul]
  have h9 : (((3 : ℕ) : ℂ) ^ 2) ≠ 0 := by norm_num
  field_simp [h9]

set_option maxHeartbeats 600000 in
private lemma q3_twosite_wt8_sum {B : UnitaryErrorBasis 3} {P : Op 11 3}
    (hP : IsQMDSCode 11 3 5 B P) (i j : Fin 11) (hij : i ≠ j)
    (e : Fin 9 ≃ {k : Fin 11 // k ∈ ({i, j} : Finset _)ᶜ}) :
    ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx 9 3 => opWt γ = 6),
      ∑ a ∈ Finset.univ.filter (fun a : Fin 9 => a.1 ≠ 0),
        ∑ b ∈ Finset.univ.filter (fun b : Fin 9 => b.1 ≠ 0),
          normSqC (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace =
      (27 : ℝ) ^ 2 * 672 := by
  have hK27 : qmdsK 11 3 5 = 27 := by decide
  have hmc7 : qmdsMc 11 5 = 7 := by decide
  have hsub8 : ∀ S : Finset (Fin 9), S.card = 6 →
      ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx 9 3 => opSupp γ = S),
        ∑ a ∈ Finset.univ.filter (fun a : Fin 9 => a.1 ≠ 0),
          ∑ b ∈ Finset.univ.filter (fun b : Fin 9 => b.1 ≠ 0),
            normSqC (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace =
      (27 : ℝ) ^ 2 * 8 := by
      intro S hSc
      let T : Finset (Fin 11) := insert i (insert j (S.image fun k => (e k).1))
      have hi_not : i ∉ insert j (S.image fun k => (e k).1) := by
        simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨hij, fun k _ heq => Finset.mem_compl.mp (e k).2 (by simp [heq])⟩
      have hj_not : j ∉ S.image fun k => (e k).1 := by
        intro h; rcases Finset.mem_image.mp h with ⟨k, _, heq⟩
        exact Finset.mem_compl.mp (e k).2 (by simp [heq])
      have hT_card : T.card = 8 := by
        rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not,
            Finset.card_image_of_injective _ (fun x y h => e.injective (Subtype.ext h)), hSc]
      have hTc_card : Tᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hT_card]
      obtain ⟨_, hPiI, hPiTr⟩ := qmds_twirl_proj hP Tᶜ (by omega)
      -- Use subset_swap_A directly!
      have hsum_subT : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx 11 3 => opSupp α ⊆ T),
          normSqC (tensorOp B α * P).trace = (27 : ℝ) ^ 2 * 9 := by
        rw [subset_swap_A B T P hP.herm, hT_card]
        -- Show ((partialTrace Tᶜ P * partialTrace Tᶜ P).trace).re = 1 from hPiI & hPiTr!
        have htr2 : (liftedReduced Tᶜ P * liftedReduced Tᶜ P).trace = (27 : ℂ) * (9 : ℂ) ^ 3 := by
          rw [hPiI, hPiTr, hK27, hTc_card]; push_cast; ring
        let eG : (SubConfig Tᶜ 3 × SubConfig Tᶜᶜ 3) ≃ QConfig 11 3 :=
          { toFun := fun p => glueConfig Tᶜ p.1 p.2
            invFun := fun x => (fun k => x k.1, fun k => x k.1)
            left_inv := fun ⟨z, w⟩ => Prod.ext (funext fun k => by simp [glueConfig, k.2])
              (funext fun k => by simp [glueConfig, Finset.mem_compl.mp k.2])
            right_inv := fun x => funext fun k => by by_cases hk : k ∈ Tᶜ <;> simp [glueConfig, hk] }
        have htr_comp : (liftedReduced Tᶜ P * liftedReduced Tᶜ P).trace =
            (3 : ℂ) ^ 9 * (partialTrace Tᶜ P * partialTrace Tᶜ P).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, liftedReduced, liftOp,
            Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hTc_card]
          rw [← Equiv.sum_comp eG, Fintype.sum_prod_type]
          trans ∑ z₁ : SubConfig Tᶜ 3, ∑ x : SubConfig Tᶜᶜ 3, ∑ y : SubConfig Tᶜᶜ 3,
              (((3 : ℕ) : ℂ) ^ 3 * partialTrace Tᶜ P x y) *
              (((3 : ℕ) : ℂ) ^ 3 * partialTrace Tᶜ P y x)
          · refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun x _ => ?_
            rw [← Equiv.sum_comp eG, Fintype.sum_prod_type, Finset.sum_eq_single z₁]
            · refine Finset.sum_congr rfl fun y _ => ?_
              have hz : ∀ k : {k // k ∈ Tᶜ}, eG (z₁, x) k.1 = eG (z₁, y) k.1 := fun k => by simp [eG, glueConfig, k.2]
              have hz' : ∀ k : {k // k ∈ Tᶜ}, eG (z₁, y) k.1 = eG (z₁, x) k.1 := fun k => (hz k).symm
              have hx : (fun k : {k // k ∈ Tᶜᶜ} => eG (z₁, x) k.1) = x := by
                funext k; simp [eG, glueConfig, Finset.mem_compl.mp k.2]
              have hy : (fun k : {k // k ∈ Tᶜᶜ} => eG (z₁, y) k.1) = y := by
                funext k; simp [eG, glueConfig, Finset.mem_compl.mp k.2]
              rw [if_pos hz, if_pos hz', one_mul, one_mul, hx, hy]
            · intro z₂ _ hne; refine Finset.sum_eq_zero fun y _ => ?_
              have hnot : ¬ ∀ k : {k // k ∈ Tᶜ}, eG (z₁, x) k.1 = eG (z₂, y) k.1 := by
                intro hall; apply hne; funext k; have := hall k; simp [eG, glueConfig, k.2] at this; exact this.symm
              rw [if_neg hnot]; ring
            · intro h; exact absurd (Finset.mem_univ z₁) h
          · rw [Finset.sum_const, Finset.card_univ]
            have hcardZ : Fintype.card (SubConfig Tᶜ 3) = 27 := by
              simp [SubConfig, Fintype.card_pi, hT_card]
            rw [hcardZ, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by norm_num; ring
        rw [htr_comp] at htr2
        have h39 : (3 : ℂ) ^ 9 ≠ 0 := by norm_num
        have hnum : (27 : ℂ) * (9 : ℂ) ^ 3 = (3 : ℂ) ^ 9 * 1 := by norm_num
        rw [hnum] at htr2
        have hpt1 : (partialTrace Tᶜ P * partialTrace Tᶜ P).trace = 1 := mul_left_cancel₀ h39 htr2
        rw [hpt1, Complex.one_re]; norm_num
      -- Subtract the identity α = 0 (weight 0, contributes 27² * 1); all weights 1..7 vanish by qmds_trace_E_mul_P_zero!
      let α0 : BasisIdx 11 3 := fun _ => ⟨0, by decide⟩
      have hsplit : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx 11 3 => opSupp α ⊆ T),
            normSqC (tensorOp B α * P).trace =
          (27 : ℝ) ^ 2 + ∑ α ∈ Finset.univ.filter (fun α : BasisIdx 11 3 => opSupp α = T),
            normSqC (tensorOp B α * P).trace := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun α : BasisIdx 11 3 => opSupp α ⊆ T)) (fun α => opSupp α = T)]
        have h1 : (Finset.univ.filter (fun α : BasisIdx 11 3 => opSupp α ⊆ T)).filter (fun α => opSupp α = T) =
            Finset.univ.filter (fun α : BasisIdx 11 3 => opSupp α = T) := by
          ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ le_rfl, h⟩⟩
        have h2 : ∑ α ∈ (Finset.univ.filter (fun α : BasisIdx 11 3 => opSupp α ⊆ T)).filter (fun α => ¬opSupp α = T),
            normSqC (tensorOp B α * P).trace = (27 : ℝ) ^ 2 := by
          have hmem0 : α0 ∈ (Finset.univ.filter (fun α : BasisIdx 11 3 => opSupp α ⊆ T)).filter (fun α => ¬opSupp α = T) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hemp : opSupp α0 = ∅ := by simp [opSupp, α0]
            exact ⟨hemp ▸ Finset.empty_subset T, fun h => by rw [hemp] at h; have := congr_arg Finset.card h; simp [hT_card] at this⟩
          rw [Finset.sum_eq_single α0]
          · rw [tensorOp_zero, Matrix.one_mul, hP.trace_eq]
            have hK3 : 3 ^ (11 + 2 - 2 * 5) = 27 := by decide
            rw [hK3]; simp [normSqC, sq]
          · intro α hα hne
            rw [Finset.mem_filter, Finset.mem_filter] at hα
            have hlt : opWt α < 8 := by
              rw [← hT_card]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hα.1.2, hα.2⟩)
            have hpos : 1 ≤ opWt α := by
              by_contra h0; push Not at h0
              have hemp : opSupp α = ∅ := Finset.card_eq_zero.mp (by dsimp [opWt] at h0; omega)
              apply hne; funext k
              have hk : k ∉ opSupp α := hemp ▸ Finset.notMem_empty k
              simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
              exact Fin.ext hk
            have hle7 : opWt α ≤ qmdsMc 11 5 := by rw [hmc7]; omega
            rw [qmds_trace_E_mul_P_zero hP α hpos hle7, normSqC_eq_zero_iff]
          · intro h; exact absurd hmem0 h
        rw [h1, h2, add_comm]
      have heq_T : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx 11 3 => opSupp α = T),
            normSqC (tensorOp B α * P).trace =
          ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx 9 3 => opSupp γ = S),
            ∑ a ∈ Finset.univ.filter (fun a : Fin 9 => a.1 ≠ 0),
              ∑ b ∈ Finset.univ.filter (fun b : Fin 9 => b.1 ≠ 0),
                normSqC (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace := by
        symm
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => insertBasisIdx2 i j hij e p.1.2 p.2 p.1.1) ?_ ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨⟨γ, a⟩, b⟩ hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨hγS, ha0⟩, hb0⟩
          ext k; simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, T,
            Finset.mem_insert, Finset.mem_image]
          by_cases hk1 : k = i
          · subst hk1; simp [insertBasisIdx2, ha0]
          · by_cases hk2 : k = j
            · subst hk2; simp [insertBasisIdx2, hk1, hb0]
            · simp only [insertBasisIdx2, hk1, hk2, ↓reduceDIte, false_or]
              constructor
              · intro h; refine ⟨e.symm ⟨k, by simp [hk1, hk2]⟩, ?_, by simp⟩
                rw [← hγS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              · rintro ⟨m, hmS, rfl⟩
                rw [← hγS] at hmS; simpa using (Finset.mem_filter.mp hmS).2
        · rintro ⟨⟨γ₁, a₁⟩, b₁⟩ _ ⟨⟨γ₂, a₂⟩, b₂⟩ _ heq
          have ha : a₁ = a₂ := by have := congr_fun heq i; simpa [insertBasisIdx2] using this
          have hb : b₁ = b₂ := by have := congr_fun heq j; simpa [insertBasisIdx2, hij.symm] using this
          have hγ : γ₁ = γ₂ := funext fun k => by
            have := congr_fun heq (e k).1
            have hm := Finset.mem_compl.mp (e k).2
            have h1 : (e k).1 ≠ i := fun h => hm (by simp [h])
            have h2 : (e k).1 ≠ j := fun h => hm (by simp [h])
            simpa [insertBasisIdx2, h1, h2] using this
          subst ha; subst hb; subst hγ; rfl
        · intro α hα
          have hαT : opSupp α = T := (Finset.mem_filter.mp hα).2
          let γ : BasisIdx 9 3 := fun k => α (e k).1
          have hγS : opSupp γ = S := by
            ext k; simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, γ]
            have hmem : (e k).1 ∈ opSupp α ↔ (e k).1 ∈ T := by rw [hαT]
            simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_insert,
              Finset.mem_image] at hmem
            have hm := Finset.mem_compl.mp (e k).2
            have h1 : (e k).1 ≠ i := fun h => hm (by simp [h])
            have h2 : (e k).1 ≠ j := fun h => hm (by simp [h])
            simp only [h1, h2, false_or] at hmem
            rw [hmem]; constructor
            · rintro ⟨m, hmS, heq⟩; exact (e.injective (Subtype.ext heq)) ▸ hmS
            · intro hkS; exact ⟨k, hkS, rfl⟩
          have hai : (α i).1 ≠ 0 := by
            have : i ∈ opSupp α := hαT ▸ Finset.mem_insert_self i _
            exact (Finset.mem_filter.mp this).2
          have haj : (α j).1 ≠ 0 := by
            have : j ∈ opSupp α := hαT ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j _)
            exact (Finset.mem_filter.mp this).2
          refine ⟨⟨⟨γ, α i⟩, α j⟩, ?_, funext fun k => ?_⟩
          · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨hγS, hai⟩, haj⟩
          · by_cases hk1 : k = i
            · subst hk1; simp [insertBasisIdx2]
            · by_cases hk2 : k = j
              · subst hk2; simp [insertBasisIdx2, hk1]
              · simp [insertBasisIdx2, hk1, hk2, γ]
      rw [← heq_T]; linarith [hsum_subT, hsplit]
  have hpart : ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx 9 3 => opWt γ = 6),
        ∑ a ∈ Finset.univ.filter (fun a : Fin 9 => a.1 ≠ 0),
          ∑ b ∈ Finset.univ.filter (fun b : Fin 9 => b.1 ≠ 0),
            normSqC (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace =
      ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 6,
        ∑ γ ∈ Finset.univ.filter (fun γ : BasisIdx 9 3 => opSupp γ = S),
          ∑ a ∈ Finset.univ.filter (fun a : Fin 9 => a.1 ≠ 0),
            ∑ b ∈ Finset.univ.filter (fun b : Fin 9 => b.1 ≠ 0),
              normSqC (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun γ : BasisIdx 9 3 => opWt γ = 6))
      (t := (Finset.univ : Finset (Fin 9)).powersetCard 6) (g := opSupp)
      (fun γ hγ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hγ).2⟩)]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hfilt : (Finset.univ.filter (fun γ : BasisIdx 9 3 => opWt γ = 6)).filter (fun γ => opSupp γ = S) =
        Finset.univ.filter (fun γ : BasisIdx 9 3 => opSupp γ = S) := by
      ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; simp only [opWt, h]; exact (Finset.mem_powersetCard.mp hS).2
    rw [hfilt]
  rw [hpart]
  trans ∑ _S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 6, ((27 : ℝ) ^ 2 * 8)
  · exact Finset.sum_congr rfl fun S hS => hsub8 S (Finset.mem_powersetCard.mp hS).2
  · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hc96 : (9 : ℕ).choose 6 = 84 := by decide
    rw [hc96]; norm_num

private lemma haar2Design_ueb_ortho {B : UnitaryErrorBasis 3}
    {ι : Type*} [Fintype ι] {w : ι → ℝ} {v : ι → Fin 3 → ℂ}
    (hD : IsHaar2Design w v) (a a' : Fin 9) (ha : a.1 ≠ 0) (ha' : a'.1 ≠ 0) :
    ∑ α : ι, (w α : ℂ) * (rankOne (v α) * (B.U a)ᴴ).trace * star ((rankOne (v α) * (B.U a')ᴴ).trace) =
    if a = a' then (4 : ℂ)⁻¹ else 0 := by
  have htr_U_zero : ∀ x : Fin 9, x.1 ≠ 0 → (B.U x)ᴴ.trace = 0 := by
    intro x hx
    have h0 : x ≠ ⟨0, by decide⟩ := fun h => hx (congr_arg Fin.val h)
    have horth := B.ortho ⟨0, by decide⟩ x
    rw [B.U_zero, Matrix.conjTranspose_one, Matrix.one_mul, if_neg (Ne.symm h0)] at horth
    have hst := congr_arg star horth
    simpa [Matrix.trace_conjTranspose] using hst
  have hterm : ∀ α : ι, (rankOne (v α) * (B.U a)ᴴ).trace * star ((rankOne (v α) * (B.U a')ᴴ).trace) =
      ∑ x₁ : Fin 3, ∑ y₁ : Fin 3, ∑ x₂ : Fin 3, ∑ y₂ : Fin 3,
        (v α x₁ * star (v α y₁) * (v α x₂ * star (v α y₂))) *
          (star (B.U a x₁ y₁) * B.U a' y₂ x₂) := by
    intro α
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      rankOne, Matrix.of_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => by ring
  simp_rw [mul_assoc, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]; trans ∑ x₁ : Fin 3, ∑ y₁ : Fin 3, ∑ x₂ : Fin 3, ∑ y₂ : Fin 3,
      (∑ α : ι, (w α : ℂ) * (v α x₁ * star (v α y₁) * (v α x₂ * star (v α y₂)))) *
        (star (B.U a x₁ y₁) * B.U a' y₂ x₂)
  · refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
  · have hdes : ∀ x₁ y₁ x₂ y₂ : Fin 3,
        ∑ α : ι, (w α : ℂ) * (v α x₁ * star (v α y₁) * (v α x₂ * star (v α y₂))) =
        ((3 : ℂ) * 4)⁻¹ * ((if x₁ = y₁ ∧ x₂ = y₂ then (1 : ℂ) else 0) +
                           (if x₁ = y₂ ∧ x₂ = y₁ then (1 : ℂ) else 0)) := by
      intro x₁ y₁ x₂ y₂
      have h1 := hD x₁ x₂ y₁ y₂
      rw [h1]
      simp only [siteSymmProj, Matrix.of_apply, Nat.cast_ofNat]
      push_cast; ring
    simp_rw [hdes, mul_add, add_mul, Finset.sum_add_distrib]
    have hpart1 : ∑ x₁ : Fin 3, ∑ y₁ : Fin 3, ∑ x₂ : Fin 3, ∑ y₂ : Fin 3,
        ((3 : ℂ) * 4)⁻¹ * (if x₁ = y₁ ∧ x₂ = y₂ then (1 : ℂ) else 0) *
          (star (B.U a x₁ y₁) * B.U a' y₂ x₂) = 0 := by
      have h1 : ∀ x₁ : Fin 3, ∑ y₁ : Fin 3, ∑ x₂ : Fin 3, ∑ y₂ : Fin 3,
          ((3 : ℂ) * 4)⁻¹ * (if x₁ = y₁ ∧ x₂ = y₂ then (1 : ℂ) else 0) *
            (star (B.U a x₁ y₁) * B.U a' y₂ x₂) =
          ((3 : ℂ) * 4)⁻¹ * star (B.U a x₁ x₁) * (B.U a').trace := by
        intro x₁
        rw [Finset.sum_eq_single x₁]
        · simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single x₂]
          · simp; ring
          · intro y₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ x₂) h
        · intro y₁ _ hne; exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ x₁) h
      simp_rw [h1]
      have hta' : (B.U a').trace = 0 := by
        have := congr_arg star (htr_U_zero a' ha')
        simpa [Matrix.trace_conjTranspose] using this
      simp [hta']
    have hpart2 : ∑ x₁ : Fin 3, ∑ y₁ : Fin 3, ∑ x₂ : Fin 3, ∑ y₂ : Fin 3,
        ((3 : ℂ) * 4)⁻¹ * (if x₁ = y₂ ∧ x₂ = y₁ then (1 : ℂ) else 0) *
          (star (B.U a x₁ y₁) * B.U a' y₂ x₂) =
        if a = a' then (4 : ℂ)⁻¹ else 0 := by
      have h1 : ∀ x₁ y₁ : Fin 3, ∑ x₂ : Fin 3, ∑ y₂ : Fin 3,
          ((3 : ℂ) * 4)⁻¹ * (if x₁ = y₂ ∧ x₂ = y₁ then (1 : ℂ) else 0) *
            (star (B.U a x₁ y₁) * B.U a' y₂ x₂) =
          ((3 : ℂ) * 4)⁻¹ * (star (B.U a x₁ y₁) * B.U a' x₁ y₁) := by
        intro x₁ y₁
        rw [Finset.sum_eq_single y₁]
        · rw [Finset.sum_eq_single x₁]
          · simp
          · intro y₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ x₁) h
        · intro x₂ _ hne; exact Finset.sum_eq_zero fun y₂ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ y₁) h
      simp_rw [h1, ← Finset.mul_sum]
      have horth : ∑ x₁ : Fin 3, ∑ y₁ : Fin 3, star (B.U a x₁ y₁) * B.U a' x₁ y₁ =
          ((B.U a)ᴴ * B.U a').trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
      rw [horth, B.ortho a a']
      split_ifs <;> norm_num
    rw [hpart1, zero_add, hpart2]

/-- Abstract 2-site product-design quadratic average identity (avoids unfolding heavy matrix terms). -/
private lemma prod_quad_avg_ortho {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq κ]
    (S : Finset κ) (w₁ : ι₁ → ℂ) (w₂ : ι₂ → ℂ)
    (f₁ : ι₁ → κ → ℂ) (f₂ : ι₂ → κ → ℂ) (T : κ → κ → ℂ) (c : ℂ)
    (h1 : ∀ a ∈ S, ∀ a' ∈ S, ∑ α : ι₁, w₁ α * f₁ α a * star (f₁ α a') = if a = a' then c else 0)
    (h2 : ∀ b ∈ S, ∀ b' ∈ S, ∑ α : ι₂, w₂ α * f₂ α b * star (f₂ α b') = if b = b' then c else 0) :
    ∑ α₁ : ι₁, ∑ α₂ : ι₂, w₁ α₁ * w₂ α₂ *
      ((∑ a ∈ S, ∑ b ∈ S, f₁ α₁ a * f₂ α₂ b * T a b) *
       star (∑ a ∈ S, ∑ b ∈ S, f₁ α₁ a * f₂ α₂ b * T a b)) =
    (c * c) * ∑ a ∈ S, ∑ b ∈ S, T a b * star (T a b) := by
  have hexp : ∀ α₁ α₂,
      w₁ α₁ * w₂ α₂ *
        ((∑ a ∈ S, ∑ b ∈ S, f₁ α₁ a * f₂ α₂ b * T a b) *
         star (∑ a ∈ S, ∑ b ∈ S, f₁ α₁ a * f₂ α₂ b * T a b)) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ a' ∈ S, ∑ b' ∈ S,
        (w₁ α₁ * f₁ α₁ a * star (f₁ α₁ a')) * (w₂ α₂ * f₂ α₂ b * star (f₂ α₂ b')) *
          (T a b * star (T a' b')) := by
    intro α₁ α₂
    have hst : star (∑ a ∈ S, ∑ b ∈ S, f₁ α₁ a * f₂ α₂ b * T a b) =
        ∑ a ∈ S, ∑ b ∈ S, star (f₁ α₁ a) * star (f₂ α₂ b) * star (T a b) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_sum]; refine Finset.sum_congr rfl fun b _ => by rw [star_mul', star_mul']
    rw [hst, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => by ring
  simp_rw [hexp]
  trans ∑ a ∈ S, ∑ b ∈ S, ∑ a' ∈ S, ∑ b' ∈ S,
      (∑ α₁ : ι₁, w₁ α₁ * f₁ α₁ a * star (f₁ α₁ a')) *
      (∑ α₂ : ι₂, w₂ α₂ * f₂ α₂ b * star (f₂ α₂ b')) * (T a b * star (T a' b'))
  · trans ∑ α₁ : ι₁, ∑ a ∈ S, ∑ b ∈ S, ∑ a' ∈ S, ∑ b' ∈ S, ∑ α₂ : ι₂,
        (w₁ α₁ * f₁ α₁ a * star (f₁ α₁ a')) * (w₂ α₂ * f₂ α₂ b * star (f₂ α₂ b')) * (T a b * star (T a' b'))
    · refine Finset.sum_congr rfl fun α₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α₁ _ => by rw [Finset.mul_sum, Finset.sum_mul]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [h1 a ha a ha, h2 b hb b hb]; simp
      · intro b' hb' hne; rw [h2 b hb b' hb', if_neg (Ne.symm hne), mul_zero, zero_mul]
      · intro h; exact absurd hb h
    · intro a' ha' hne; refine Finset.sum_eq_zero fun b' _ => ?_
      rw [h1 a ha a' ha', if_neg (Ne.symm hne), zero_mul, zero_mul]
    · intro h; exact absurd ha h

/-- Abstract Bell-design quadratic average identity. -/
private lemma bell_quad_avg_ortho {ιB κ : Type*} [Fintype ιB] [DecidableEq κ]
    (S : Finset κ) (w : ιB → ℂ) (f : ιB → κ → κ → ℂ) (T : κ → κ → ℂ) (c : ℂ)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ a' ∈ S, ∀ b' ∈ S,
      ∑ α : ιB, w α * f α a b * star (f α a' b') = if a = a' ∧ b = b' then c else 0) :
    ∑ α : ιB, w α *
      ((∑ a ∈ S, ∑ b ∈ S, f α a b * T a b) *
       star (∑ a ∈ S, ∑ b ∈ S, f α a b * T a b)) =
    c * ∑ a ∈ S, ∑ b ∈ S, T a b * star (T a b) := by
  have hexp : ∀ α : ιB,
      w α * ((∑ a ∈ S, ∑ b ∈ S, f α a b * T a b) * star (∑ a ∈ S, ∑ b ∈ S, f α a b * T a b)) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ a' ∈ S, ∑ b' ∈ S,
        (w α * f α a b * star (f α a' b')) * (T a b * star (T a' b')) := by
    intro α
    have hst : star (∑ a ∈ S, ∑ b ∈ S, f α a b * T a b) =
        ∑ a ∈ S, ∑ b ∈ S, star (f α a b) * star (T a b) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_sum]; refine Finset.sum_congr rfl fun b _ => star_mul' _ _
    rw [hst, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_comm]
  trans ∑ a' ∈ S, ∑ b' ∈ S,
      (∑ α : ιB, w α * f α a b * star (f α a' b')) * (T a b * star (T a' b'))
  · refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => by rw [Finset.sum_mul]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [h a ha b hb a ha b hb]; simp
      · intro b' hb' hne; rw [h a ha b hb a ha b' hb', if_neg (fun hm => hne hm.2.symm), zero_mul]
      · intro h'; exact absurd hb h'
    · intro a' ha' hne; refine Finset.sum_eq_zero fun b' hb' => ?_
      rw [h a ha b hb a' ha' b' hb', if_neg (fun hm => hne hm.1.symm), zero_mul]
    · intro h'; exact absurd ha h'

private lemma ofReal_normSqC (z : ℂ) : (normSqC z : ℂ) = z * star z := by
  apply Complex.ext
  · simp [normSqC]
  · simp [Complex.mul_im, mul_comm]

private lemma q3_twosite_mean_prod {B : UnitaryErrorBasis 3} {P : Op 11 3}
    (hP : IsQMDSCode 11 3 5 B P) (i j : Fin 11) (hij : i ≠ j)
    (e : Fin 9 ≃ {k : Fin 11 // k ∈ ({i, j} : Finset _)ᶜ})
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {w₁ : ι₁ → ℝ} {v₁ : ι₁ → Fin 3 → ℂ} (hD₁ : IsHaar2Design w₁ v₁)
    {w₂ : ι₂ → ℝ} {v₂ : ι₂ → Fin 3 → ℂ} (hD₂ : IsHaar2Design w₂ v₂) :
    ∑ α₁ : ι₁, ∑ α₂ : ι₂, w₁ α₁ * w₂ α₂ *
      SL_A B 27 (twoSiteProj i j hij e (fun p => v₁ α₁ p.1 * v₂ α₂ p.2) P) 6 = 42 := by
  have htr_wt6 := q3_twosite_wt6_expand hP i j hij e
  have hwt8_sum := q3_twosite_wt8_sum hP i j hij e
  have hprod_tr : ∀ α₁ α₂ (a b : Fin 9),
      (rankOne2 (fun p : Fin 3 × Fin 3 => v₁ α₁ p.1 * v₂ α₂ p.2) * (tensorPairOp B a b)ᴴ).trace =
      (rankOne (v₁ α₁) * (B.U a)ᴴ).trace * (rankOne (v₂ α₂) * (B.U b)ᴴ).trace := by
    intro α₁ α₂ a b
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      rankOne2, rankOne, tensorPairOp, Matrix.of_apply, star_mul']
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
    trans ∑ x₂ : Fin 3, ∑ y₁ : Fin 3, ∑ y₂ : Fin 3,
        (v₁ α₁ x₁ * star (v₁ α₁ x₂) * star (B.U a x₁ x₂)) * (v₂ α₂ y₁ * star (v₂ α₂ y₂) * star (B.U b y₁ y₂))
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
      refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₁ _ => by rw [Finset.mul_sum]
  let W6 : Finset (BasisIdx 9 3) := Finset.univ.filter (fun γ : BasisIdx 9 3 => opWt γ = 6)
  let NZ : Finset (Fin 9) := Finset.univ.filter (fun a : Fin 9 => a.1 ≠ 0)
  let Z : ι₁ → ι₂ → BasisIdx 9 3 → ℂ := fun α₁ α₂ γ =>
    (tensorOp B γ * twoSiteProj i j hij e (fun p => v₁ α₁ p.1 * v₂ α₂ p.2) P).trace
  have hmeanC : (∑ α₁ : ι₁, ∑ α₂ : ι₂, (w₁ α₁ : ℂ) * (w₂ α₂ : ℂ) *
      (SL_A B 27 (twoSiteProj i j hij e (fun p => v₁ α₁ p.1 * v₂ α₂ p.2) P) 6 : ℂ)) = 42 := by
    have hstep1 : (∑ α₁ : ι₁, ∑ α₂ : ι₂, (w₁ α₁ : ℂ) * (w₂ α₂ : ℂ) *
          (SL_A B 27 (twoSiteProj i j hij e (fun p => v₁ α₁ p.1 * v₂ α₂ p.2) P) 6 : ℂ)) =
        ((27 : ℂ) ^ 2)⁻¹ * ∑ γ ∈ W6, ∑ α₁ : ι₁, ∑ α₂ : ι₂,
          (w₁ α₁ : ℂ) * (w₂ α₂ : ℂ) * (Z α₁ α₂ γ * star (Z α₁ α₂ γ)) := by
      have hSLA_C : ∀ α₁ α₂,
          (w₁ α₁ : ℂ) * (w₂ α₂ : ℂ) *
            (SL_A B 27 (twoSiteProj i j hij e (fun p => v₁ α₁ p.1 * v₂ α₂ p.2) P) 6 : ℂ) =
          ∑ γ ∈ W6, ((27 : ℂ) ^ 2)⁻¹ * ((w₁ α₁ : ℂ) * (w₂ α₂ : ℂ) * (Z α₁ α₂ γ * star (Z α₁ α₂ γ))) := by
        intro α₁ α₂
        simp only [SL_A, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
          Complex.ofReal_natCast, Complex.ofReal_sum]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [ofReal_normSqC]; simp only [Nat.cast_ofNat]; dsimp [Z]; ring
      trans ∑ α₁ : ι₁, ∑ α₂ : ι₂, ∑ γ ∈ W6,
          ((27 : ℂ) ^ 2)⁻¹ * ((w₁ α₁ : ℂ) * (w₂ α₂ : ℂ) * (Z α₁ α₂ γ * star (Z α₁ α₂ γ)))
      · exact Finset.sum_congr rfl fun α₁ _ => Finset.sum_congr rfl fun α₂ _ => hSLA_C α₁ α₂
      · trans ∑ α₁ : ι₁, ∑ γ ∈ W6, ∑ α₂ : ι₂,
            ((27 : ℂ) ^ 2)⁻¹ * ((w₁ α₁ : ℂ) * (w₂ α₂ : ℂ) * (Z α₁ α₂ γ * star (Z α₁ α₂ γ)))
        · exact Finset.sum_congr rfl fun α₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α₁ _ => by rw [Finset.mul_sum]
    rw [hstep1]
    have havg_γ : ∀ γ ∈ W6,
        ∑ α₁ : ι₁, ∑ α₂ : ι₂, (w₁ α₁ : ℂ) * (w₂ α₂ : ℂ) * (Z α₁ α₂ γ * star (Z α₁ α₂ γ)) =
        ((4 : ℂ)⁻¹ * (4 : ℂ)⁻¹) * ∑ a ∈ NZ, ∑ b ∈ NZ,
          (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace *
            star ((tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace) := by
      intro γ hγ
      have hwtγ : opWt γ = 6 := (Finset.mem_filter.mp hγ).2
      have hrew : ∀ α₁ α₂, Z α₁ α₂ γ =
          ∑ a ∈ NZ, ∑ b ∈ NZ,
            (rankOne (v₁ α₁) * (B.U a)ᴴ).trace * (rankOne (v₂ α₂) * (B.U b)ᴴ).trace *
              (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace := by
        intro α₁ α₂; dsimp [Z]; rw [htr_wt6 _ γ hwtγ]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hprod_tr]
      trans ∑ α₁ : ι₁, ∑ α₂ : ι₂, (w₁ α₁ : ℂ) * (w₂ α₂ : ℂ) *
          ((∑ a ∈ NZ, ∑ b ∈ NZ,
              (rankOne (v₁ α₁) * (B.U a)ᴴ).trace * (rankOne (v₂ α₂) * (B.U b)ᴴ).trace *
                (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace) *
           star (∑ a ∈ NZ, ∑ b ∈ NZ,
              (rankOne (v₁ α₁) * (B.U a)ᴴ).trace * (rankOne (v₂ α₂) * (B.U b)ᴴ).trace *
                (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace))
      · exact Finset.sum_congr rfl fun α₁ _ => Finset.sum_congr rfl fun α₂ _ => by rw [hrew α₁ α₂]
      · exact prod_quad_avg_ortho NZ (fun α => (w₁ α : ℂ)) (fun α => (w₂ α : ℂ))
          (fun α a => (rankOne (v₁ α) * (B.U a)ᴴ).trace)
          (fun α b => (rankOne (v₂ α) * (B.U b)ᴴ).trace)
          (fun a b => (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace) (4 : ℂ)⁻¹
          (fun a ha a' ha' => haar2Design_ueb_ortho hD₁ a a' (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ha').2)
          (fun b hb b' hb' => haar2Design_ueb_ortho hD₂ b b' (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hb').2)
    rw [Finset.sum_congr rfl havg_γ, ← Finset.mul_sum]
    have hwt8C : ∑ γ ∈ W6, ∑ a ∈ NZ, ∑ b ∈ NZ,
          (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace *
            star ((tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace) =
        (27 : ℂ) ^ 2 * 672 := by
      have hcast := congr_arg (fun r : ℝ => (r : ℂ)) hwt8_sum
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        (ofReal_normSqC _).symm
    rw [hwt8C]; norm_num
  have hre := congr_arg Complex.re hmeanC
  simpa [complex_re_sum] using hre

private lemma q3_twosite_mean_bell {B : UnitaryErrorBasis 3} {P : Op 11 3}
    (hP : IsQMDSCode 11 3 5 B P) (i j : Fin 11) (hij : i ≠ j)
    (e : Fin 9 ≃ {k : Fin 11 // k ∈ ({i, j} : Finset _)ᶜ})
    {ιB : Type*} [Fintype ιB]
    {wB : ιB → ℝ} {UB : ιB → Matrix (Fin 3) (Fin 3) ℂ} (hDB : IsUnitary2Design 3 wB UB) :
    ∑ α : ιB, wB α *
      SL_A B 27 (twoSiteProj i j hij e (bellState (UB α)) P) 6 = 84 := by
  have htr_U_zero : ∀ a : Fin 9, a.1 ≠ 0 → (B.U a)ᴴ.trace = 0 := by
    intro a ha
    have h0 : a ≠ ⟨0, by decide⟩ := fun h => ha (congr_arg Fin.val h)
    have horth := B.ortho ⟨0, by decide⟩ a
    rw [B.U_zero, Matrix.conjTranspose_one, Matrix.one_mul, if_neg (Ne.symm h0)] at horth
    have hst := congr_arg star horth
    simpa [Matrix.trace_conjTranspose] using hst
  have htr_wt6 := q3_twosite_wt6_expand hP i j hij e
  have hwt8_sum := q3_twosite_wt8_sum hP i j hij e
  have hhaarB : ∀ a b a' b' : Fin 9, a.1 ≠ 0 → b.1 ≠ 0 → a'.1 ≠ 0 → b'.1 ≠ 0 →
      ∑ α : ιB, (wB α : ℂ) *
        (rankOne2 (bellState (UB α)) * (tensorPairOp B a b)ᴴ).trace *
        star ((rankOne2 (bellState (UB α)) * (tensorPairOp B a' b')ᴴ).trace) =
      if a = a' ∧ b = b' then (8 : ℂ)⁻¹ else 0 := by
    intro a b a' b' ha hb ha' hb'
    have htp_eq : ∀ x y : Fin 9, (tensorPairOp B x y)ᴴ =
        Matrix.of fun p₁ p₂ : Fin 3 × Fin 3 => (B.U x)ᴴ p₁.1 p₂.1 * (B.U y)ᴴ p₁.2 p₂.2 := by
      intro x y; ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩; simp [tensorPairOp, Matrix.conjTranspose_apply, star_mul']
    have htr_rew : ∀ α : ιB,
        (rankOne2 (bellState (UB α)) * (tensorPairOp B a b)ᴴ).trace *
          star ((rankOne2 (bellState (UB α)) * (tensorPairOp B a' b')ᴴ).trace) =
        (9 : ℂ)⁻¹ * (((UB α)ᴴ * (B.U b)ᴴ * UB α * (B.U a)ᴴᵀ).trace *
          star (((UB α)ᴴ * (B.U b')ᴴ * UB α * (B.U a')ᴴᵀ).trace)) := by
      intro α
      rw [htp_eq a b, htp_eq a' b',
          trace_rankOne2_bellState (by omega) (UB α) (B.U a)ᴴ (B.U b)ᴴ,
          trace_rankOne2_bellState (by omega) (UB α) (B.U a')ᴴ (B.U b')ᴴ, star_mul']
      simp only [Nat.cast_ofNat]
      have h3 : star ((3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by simp
      rw [h3]; ring
    simp_rw [mul_assoc, htr_rew, ← mul_assoc]
    trans (9 : ℂ)⁻¹ * ∑ α : ιB, (wB α : ℂ) *
        ((UB α)ᴴ * (B.U b)ᴴ * UB α * (B.U a)ᴴᵀ).trace *
        star (((UB α)ᴴ * (B.U b')ᴴ * UB α * (B.U a')ᴴᵀ).trace)
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
    · rw [hDB.2.2.2 (B.U b)ᴴ (B.U a)ᴴᵀ (B.U b')ᴴ (B.U a')ᴴᵀ
        (htr_U_zero b hb) (by rw [Matrix.trace_transpose]; exact htr_U_zero a ha)
        (htr_U_zero b' hb') (by rw [Matrix.trace_transpose]; exact htr_U_zero a' ha')]
      have hbb' : ((B.U b)ᴴ * (B.U b')ᴴᴴ).trace = if b = b' then (3 : ℂ) else 0 := by
        rw [Matrix.conjTranspose_conjTranspose]; exact B.ortho b b'
      have haa' : ((B.U a)ᴴᵀ * (B.U a')ᴴᵀᴴ).trace = if a = a' then (3 : ℂ) else 0 := by
        have h1 : (B.U a')ᴴᵀᴴ = (B.U a')ᵀ := by
          ext r c; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
        rw [h1, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
        exact B.ortho a a'
      rw [hbb', haa']
      by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2] <;> norm_num
  let W6 : Finset (BasisIdx 9 3) := Finset.univ.filter (fun γ : BasisIdx 9 3 => opWt γ = 6)
  let NZ : Finset (Fin 9) := Finset.univ.filter (fun a : Fin 9 => a.1 ≠ 0)
  let Z : ιB → BasisIdx 9 3 → ℂ := fun α γ =>
    (tensorOp B γ * twoSiteProj i j hij e (bellState (UB α)) P).trace
  have hmeanC : (∑ α : ιB, (wB α : ℂ) *
      (SL_A B 27 (twoSiteProj i j hij e (bellState (UB α)) P) 6 : ℂ)) = 84 := by
    have hstep1 : (∑ α : ιB, (wB α : ℂ) *
          (SL_A B 27 (twoSiteProj i j hij e (bellState (UB α)) P) 6 : ℂ)) =
        ((27 : ℂ) ^ 2)⁻¹ * ∑ γ ∈ W6, ∑ α : ιB,
          (wB α : ℂ) * (Z α γ * star (Z α γ)) := by
      have hSLA_C : ∀ α : ιB,
          (wB α : ℂ) * (SL_A B 27 (twoSiteProj i j hij e (bellState (UB α)) P) 6 : ℂ) =
          ∑ γ ∈ W6, ((27 : ℂ) ^ 2)⁻¹ * ((wB α : ℂ) * (Z α γ * star (Z α γ))) := by
        intro α
        simp only [SL_A, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
          Complex.ofReal_natCast, Complex.ofReal_sum]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [ofReal_normSqC]; simp only [Nat.cast_ofNat]; dsimp [Z]; ring
      trans ∑ α : ιB, ∑ γ ∈ W6, ((27 : ℂ) ^ 2)⁻¹ * ((wB α : ℂ) * (Z α γ * star (Z α γ)))
      · exact Finset.sum_congr rfl fun α _ => hSLA_C α
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => by rw [Finset.mul_sum]
    rw [hstep1]
    have havg_γ : ∀ γ ∈ W6,
        ∑ α : ιB, (wB α : ℂ) * (Z α γ * star (Z α γ)) =
        (8 : ℂ)⁻¹ * ∑ a ∈ NZ, ∑ b ∈ NZ,
          (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace *
            star ((tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace) := by
      intro γ hγ
      have hwtγ : opWt γ = 6 := (Finset.mem_filter.mp hγ).2
      trans ∑ α : ιB, (wB α : ℂ) *
          ((∑ a ∈ NZ, ∑ b ∈ NZ,
              (rankOne2 (bellState (UB α)) * (tensorPairOp B a b)ᴴ).trace *
                (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace) *
           star (∑ a ∈ NZ, ∑ b ∈ NZ,
              (rankOne2 (bellState (UB α)) * (tensorPairOp B a b)ᴴ).trace *
                (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace))
      · exact Finset.sum_congr rfl fun α _ => by dsimp [Z]; rw [htr_wt6 _ γ hwtγ]
      · exact bell_quad_avg_ortho NZ (fun α => (wB α : ℂ))
          (fun α a b => (rankOne2 (bellState (UB α)) * (tensorPairOp B a b)ᴴ).trace)
          (fun a b => (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace) (8 : ℂ)⁻¹
          (fun a ha b hb a' ha' b' hb' => hhaarB a b a' b'
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2)
    rw [Finset.sum_congr rfl havg_γ, ← Finset.mul_sum]
    have hwt8C : ∑ γ ∈ W6, ∑ a ∈ NZ, ∑ b ∈ NZ,
          (tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace *
            star ((tensorOp B (insertBasisIdx2 i j hij e a b γ) * P).trace) =
        (27 : ℂ) ^ 2 * 672 := by
      have hcast := congr_arg (fun r : ℝ => (r : ℂ)) hwt8_sum
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        (ofReal_normSqC _).symm
    rw [hwt8C]; norm_num
  have hre := congr_arg Complex.re hmeanC
  simpa [complex_re_sum] using hre

/-- Express `rainsA' K P s` directly in terms of `SL_A B K P` via `subset_swap_A`. -/
private lemma rainsA'_eq_sum_SL_A {n q : ℕ} (B : UnitaryErrorBasis q) (K : ℕ) (hK : 0 < K)
    (P : Op n q) (hH : Pᴴ = P) (s : ℕ) (hs : s ≤ n) :
    rainsA' K P s = ((q : ℝ) ^ s)⁻¹ *
      ∑ j ∈ Finset.range (s + 1), ((n - j).choose (n - s) : ℝ) * SL_A B K P j := by
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  suffices h : ∑ j ∈ Finset.range (s + 1), ((n - j).choose (n - s) : ℝ) * SL_A B K P j =
      (q : ℝ) ^ s * rainsA' K P s by
    rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero s hq0), one_mul]
  -- Same double-counting as QuantumPrelim.quantum_macwilliams Part 2!
  have hswap : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
          normSqC (tensorOp B α * P).trace =
      (q : ℝ) ^ s * (K : ℝ) ^ 2 * rainsA' K P s := by
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
          normSqC (tensorOp B α * P).trace =
        (q : ℝ) ^ s * ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re := fun S hS => by
      rw [subset_swap_A B S P hH, (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, rainsA']
    field_simp [hK0]
  have hcount : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
          normSqC (tensorOp B α * P).trace =
      (K : ℝ) ^ 2 * ∑ j ∈ Finset.range (s + 1), ((n - j).choose (n - s) : ℝ) * SL_A B K P j := by
    have hre : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
            normSqC (tensorOp B α * P).trace =
        ∑ α : BasisIdx n q,
          ((((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S => opSupp α ⊆ S)).card : ℝ) *
            normSqC (tensorOp B α * P).trace := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hre]
    have hcard : ∀ α : BasisIdx n q,
        (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S => opSupp α ⊆ S)).card =
        if opWt α ≤ s then (n - opWt α).choose (n - s) else 0 := by
      intro α
      by_cases hle : opWt α ≤ s
      · rw [if_pos hle]
        have hbij : (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S => opSupp α ⊆ S)).card =
            ((opSupp α)ᶜ.powersetCard (s - opWt α)).card := by
          refine Finset.card_bij (fun S _ => S \ opSupp α) ?_ ?_ ?_
          · intro S hS
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
            rw [Finset.mem_powersetCard]
            exact ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
              by rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, opWt]⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            rw [Finset.mem_filter] at hS₁ hS₂
            rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
          · intro T hT
            rw [Finset.mem_powersetCard] at hT
            have hdisj : Disjoint T (opSupp α) := Finset.disjoint_right.mpr fun x hx hxt =>
              Finset.mem_compl.mp (hT.1 hxt) hx
            refine ⟨T ∪ opSupp α, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hT.2, ← opWt]; omega⟩,
                Finset.subset_union_right⟩
            · exact Finset.union_sdiff_cancel_right hdisj
        rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, ← opWt]
        have hle' : s - opWt α ≤ n - opWt α := by omega
        rw [← Nat.choose_symm hle']; congr 1; omega
      · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS hsub
        have := Finset.card_le_card hsub
        rw [(Finset.mem_powersetCard.mp hS).2] at this
        exact hle this
    simp_rw [hcard]
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1)) (g := opWt)
      (fun α _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have := Finset.card_le_univ (opSupp α); simpa [opWt] using this)))]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j => j ≤ s)]
    have hfilt1 : (Finset.range (n + 1)).filter (fun j => j ≤ s) = Finset.range (s + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hfilt0 : ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬j ≤ s),
        ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
          ((if opWt α ≤ s then (n - opWt α).choose (n - s) else 0 : ℕ) : ℝ) *
            normSqC (tensorOp B α * P).trace = 0 := by
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun α hα => ?_
      have hjgt := (Finset.mem_filter.mp hj).2
      have hwt := (Finset.mem_filter.mp hα).2
      simp [hwt, hjgt]
    rw [hfilt1, hfilt0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hterm : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
        ((if opWt α ≤ s then (n - opWt α).choose (n - s) else 0 : ℕ) : ℝ) *
          normSqC (tensorOp B α * P).trace =
        ((n - j).choose (n - s) : ℝ) *
          ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
            normSqC (tensorOp B α * P).trace := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α hα => by
        rw [(Finset.mem_filter.mp hα).2, if_pos hjle]
    rw [hterm, SL_A]; field_simp [hK0]
  have heq := hcount.symm.trans hswap
  have hK2 : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hK0
  exact mul_left_cancel₀ hK2 (by linarith)

/-- **Theorem 2(c) (Eq. (18), Two-Site Distance Barrier on `((11, 3^3, 5))_3`)**:
For any hypothetical `((11, 27, 5))_3` QMDS code `P`, any two distinct sites `{i, j}`,
and any pure two-qutrit state `|ψ⟩ ∈ S(ℂ^9)`, the projected `((9, 27, ≥ 3))_3` code
`P_ψ = 9 ⟨ψ|_{i,j} P |ψ⟩_{i,j}` satisfies:
1. `P_ψ` is a rank-`27` Hermitian projector with `A_0 = 1, A_1 = ... = A_5 = 0, B_0 = 1, B_1 = B_2 = 0`.
2. Letting `t := A_6(P_ψ)`, MacWilliams uniquely determines `B_3 = t`, `A_7 = 288 - 3t`,
   `A_8 = 144 + 3t`, `A_9 = 296 - t`, and the top operator Rains shadow satisfies
   `S_9(P_ψ) = (t - 24) / 373248 ≥ 0`, forcing `24 ≤ t ≤ 96` (ruling out distance `4`).
3. Over any product Haar 2-design on `S(ℂ^3) × S(ℂ^3)`, `𝔼[A_6(P_{v_1 ⊗ v_2})] = 42`, and over
   any unitary 2-design on `U(3)`, `𝔼[A_6(P_{Φ_U})] = 84`! -/
theorem q3_twosite_pinch_barrier {B : UnitaryErrorBasis 3} {P : Op 11 3}
    (hP : IsQMDSCode 11 3 5 B P)
    (i j : Fin 11) (hij : i ≠ j)
    (e : Fin 9 ≃ {k : Fin 11 // k ∈ ({i, j} : Finset _)ᶜ})
    (ψ : Fin 3 × Fin 3 → ℂ) (hψ : ∑ p : Fin 3 × Fin 3, normSqC (ψ p) = 1)
    {ι₁ ι₂ ιB : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ιB]
    {w₁ : ι₁ → ℝ} {v₁ : ι₁ → Fin 3 → ℂ} (hD₁ : IsHaar2Design w₁ v₁)
    {w₂ : ι₂ → ℝ} {v₂ : ι₂ → Fin 3 → ℂ} (hD₂ : IsHaar2Design w₂ v₂)
    {wB : ιB → ℝ} {UB : ιB → Matrix (Fin 3) (Fin 3) ℂ} (hDB : IsUnitary2Design 3 wB UB) :
    let Pψ := twoSiteProj i j hij e ψ P
    let t := SL_A B 27 Pψ 6
    Pψᴴ = Pψ ∧ Pψ * Pψ = Pψ ∧ Pψ.trace = 27 ∧
    SL_A B 27 Pψ 0 = 1 ∧ (∀ r, 1 ≤ r → r ≤ 5 → SL_A B 27 Pψ r = 0) ∧
    SL_B B 27 Pψ 0 = 1 ∧ SL_B B 27 Pψ 1 = 0 ∧ SL_B B 27 Pψ 2 = 0 ∧
    SL_B B 27 Pψ 3 = t ∧
    SL_A B 27 Pψ 7 = 288 - 3 * t ∧
    SL_A B 27 Pψ 8 = 144 + 3 * t ∧
    SL_A B 27 Pψ 9 = 296 - t ∧
    opShadow 27 Pψ 9 = (t - 24) / 373248 ∧
    24 ≤ t ∧ t ≤ 96 ∧
    (∑ α₁ : ι₁, ∑ α₂ : ι₂, w₁ α₁ * w₂ α₂ *
      SL_A B 27 (twoSiteProj i j hij e (fun p => v₁ α₁ p.1 * v₂ α₂ p.2) P) 6 = 42) ∧
    (∑ α : ιB, wB α *
      SL_A B 27 (twoSiteProj i j hij e (bellState (UB α)) P) 6 = 84) := by
  intro Pψ t
  have hK27 : qmdsK 11 3 5 = 27 := by decide
  have hmc7 : qmdsMc 11 5 = 7 := by decide
  obtain ⟨hH, hI, hTr, hB0, hBr0, hA0, hAr0⟩ := twoSiteProj_basic hP (by omega) i j hij e ψ hψ
  rw [hK27] at hTr hB0 hBr0 hA0 hAr0
  rw [hmc7] at hAr0
  have hB1 : SL_B B 27 Pψ 1 = 0 := hBr0 1 le_rfl (by omega)
  have hB2 : SL_B B 27 Pψ 2 = 0 := hBr0 2 (by omega) (by omega)
  have hA1 : SL_A B 27 Pψ 1 = 0 := hAr0 1 (by omega) (by omega)
  have hA2 : SL_A B 27 Pψ 2 = 0 := hAr0 2 (by omega) (by omega)
  have hA3 : SL_A B 27 Pψ 3 = 0 := hAr0 3 (by omega) (by omega)
  have hA4 : SL_A B 27 Pψ 4 = 0 := hAr0 4 (by omega) (by omega)
  have hA5 : SL_A B 27 Pψ 5 = 0 := hAr0 5 (by omega) (by omega)
  have hA0' : SL_A B 27 Pψ 0 = 1 := hA0
  have hB0' : SL_B B 27 Pψ 0 = 1 := hB0
  have hmw6 := quantum_macwilliams B 27 (by omega) Pψ hH 6 (by omega)
  have hmw7 := quantum_macwilliams B 27 (by omega) Pψ hH 7 (by omega)
  have hmw8 := quantum_macwilliams B 27 (by omega) Pψ hH 8 (by omega)
  have hmw9 := quantum_macwilliams B 27 (by omega) Pψ hH 9 (by omega)
  have hc96 : Nat.choose 9 6 = 84 := by decide
  have hc93 : Nat.choose 9 3 = 84 := by decide
  have hc97 : Nat.choose 9 7 = 36 := by decide
  have hc92 : Nat.choose 9 2 = 36 := by decide
  have hc98 : Nat.choose 9 8 = 9 := by decide
  have hc91 : Nat.choose 9 1 = 9 := by decide
  have hc94 : Nat.choose 9 4 = 126 := by decide
  have hc95 : Nat.choose 9 5 = 126 := by decide
  have hc32 : Nat.choose 3 2 = 3 := by decide
  have hc31 : Nat.choose 3 1 = 3 := by decide
  have hB3 : SL_B B 27 Pψ 3 = t := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, hA0', hA1, hA2, hA3,
      hA4, hA5, hB0', hB1, hB2] at hmw6
    norm_num [t, hc96, hc93] at hmw6 ⊢; linarith
  have hA7 : SL_A B 27 Pψ 7 = 288 - 3 * t := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, hA0', hA1, hA2, hA3,
      hA4, hA5, hB0', hB1, hB2] at hmw7
    norm_num [t, hc97, hc92, hc32] at hmw7 ⊢; linarith
  have hA8 : SL_A B 27 Pψ 8 = 144 + 3 * t := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, hA0', hA1, hA2, hA3,
      hA4, hA5, hB0', hB1] at hmw8
    norm_num [t, hA7, hc98, hc91, hc31] at hmw8 ⊢; linarith
  have hA9 : SL_A B 27 Pψ 9 = 296 - t := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, hA0', hA1, hA2, hA3,
      hA4, hA5, hB0'] at hmw9
    norm_num [t, hA7, hA8] at hmw9 ⊢; linarith
  have hA'0 : rainsA' 27 Pψ 0 = 1 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 0 (by omega)]
    simp [hA0']
  have hA'1 : rainsA' 27 Pψ 1 = 3 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 1 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0', hA1]; norm_num [hc98]
  have hA'2 : rainsA' 27 Pψ 2 = 4 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 2 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0', hA1, hA2]; norm_num [hc97]
  have hA'3 : rainsA' 27 Pψ 3 = 84 / 27 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 3 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0', hA1, hA2, hA3]; norm_num [hc96]
  have hA'4 : rainsA' 27 Pψ 4 = 126 / 81 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 4 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0', hA1, hA2, hA3, hA4]; norm_num [hc95]
  have hA'5 : rainsA' 27 Pψ 5 = 126 / 243 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 5 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0', hA1, hA2, hA3, hA4, hA5]; norm_num [hc94]
  have hA'6 : rainsA' 27 Pψ 6 = (84 + t) / 729 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 6 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0', hA1, hA2, hA3, hA4, hA5]
    norm_num [t, hc93]; ring
  have hA'7 : rainsA' 27 Pψ 7 = 324 / 2187 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 7 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0', hA1, hA2, hA3, hA4, hA5, hA7]
    norm_num [t, hc92, hc32]
  have hA'8 : rainsA' 27 Pψ 8 = 729 / 6561 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 8 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0', hA1, hA2, hA3, hA4, hA5, hA7, hA8]
    norm_num [t, hc91, hc31]; ring
  have hA'9 : rainsA' 27 Pψ 9 = 729 / 19683 := by
    rw [rainsA'_eq_sum_SL_A B 27 (by omega) Pψ hH 9 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0', hA1, hA2, hA3, hA4, hA5, hA7, hA8, hA9]
    norm_num [t]; ring
  have hS9_eq : opShadow 27 Pψ 9 = (t - 24) / 373248 := by
    rw [opShadow_eq_sum_rainsA' 27 Pψ 9]
    have hk : ∀ s : ℕ, s ≤ 9 → krawtchouk 9 s 9 = (-1 : ℤ) ^ s := by
      intro s hs; interval_cases s <;> decide
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      hk 0 (by omega), hk 1 (by omega), hk 2 (by omega), hk 3 (by omega), hk 4 (by omega),
      hk 5 (by omega), hk 6 (by omega), hk 7 (by omega), hk 8 (by omega), hk 9 (by omega),
      hA'0, hA'1, hA'2, hA'3, hA'4, hA'5, hA'6, hA'7, hA'8, hA'9]
    norm_num; ring
  have hS9_nn : 0 ≤ opShadow 27 Pψ 9 := opShadow_nonneg 27 hH hI 9
  have hA7_nn : 0 ≤ SL_A B 27 Pψ 7 := by
    simp only [SL_A]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ => normSqC_nonneg _)
  have ht_lo : 24 ≤ t := by rw [hS9_eq] at hS9_nn; linarith
  have ht_hi : t ≤ 96 := by rw [hA7] at hA7_nn; linarith
  exact ⟨hH, hI, hTr, hA0', hAr0, hB0', hB1, hB2, hB3, hA7, hA8, hA9, hS9_eq, ht_lo, ht_hi,
    q3_twosite_mean_prod hP i j hij e hD₁ hD₂, q3_twosite_mean_bell hP i j hij e hDB⟩

end PureProjectionRigidity

/-! ### Part 5: Exact `q = 3` Rains Shadow Exclusions (used by Theorem 3 `thm:q3`) -/

/-- Exact rational certification of every `q = 3` QMDS parameter pair `(n, d)` with
`2d - 2 ≤ n ≤ d + 7` (Huber–Grassl bound at `q = 3`) and (`d ≥ 7` or (`d = 6` and `n > 10`)):
every such pair has a strictly negative Rains shadow `scaledShadowInt n (n - d + 1) 3 j < 0`! -/
theorem q3_shadow_exclusions_for_thm3 (n d : ℕ) (hd : 6 ≤ d)
    (hlo : 2 * d - 2 ≤ n) (hhi : n ≤ d + 7) (hgt : d ≥ 7 ∨ (d = 6 ∧ 10 < n)) :
    ∃ j : ℕ, j ≤ n ∧ formalShadow n (n - d + 1) 3 j < 0 := by
  -- Note 2*d - 2 ≤ d + 7 implies d ≤ 9!
  have hd_le : d ≤ 9 := by omega
  have hneg_of_int : ∀ (j : ℕ), j ≤ n → scaledShadowInt n (n - d + 1) 3 j < 0 →
      ∃ j' : ℕ, j' ≤ n ∧ formalShadow n (n - d + 1) 3 j' < 0 := by
    intro j hj hlt
    refine ⟨j, hj, ?_⟩
    rw [formalShadow_eq_cast]
    simp only [formalShadowQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat]
    have hnum : (scaledShadowInt n (n - d + 1) 3 j : ℝ) < 0 := by exact_mod_cast hlt
    have hden : (0 : ℝ) < (2 : ℝ) ^ n * (3 : ℝ) ^ (n - d + 1) := by positivity
    exact div_neg_of_neg_of_pos hnum hden
  -- Check each of the finite cases (d ∈ {6, 7, 8, 9}, n ∈ [2d - 2, d + 7]):
  interval_cases d
  · -- d = 6, n ∈ {11, 12, 13}:
    have hn_lo : 11 ≤ n := by omega
    have hn_hi : n ≤ 13 := by omega
    interval_cases n
    · exact hneg_of_int 11 (by omega) (by decide)
    · exact hneg_of_int 11 (by omega) (by decide)
    · exact hneg_of_int 13 (by omega) (by decide)
  · -- d = 7, n ∈ {12, 13, 14}:
    interval_cases n
    · exact hneg_of_int 12 (by omega) (by decide)
    · exact hneg_of_int 12 (by omega) (by decide)
    · exact hneg_of_int 14 (by omega) (by decide)
  · -- d = 8, n ∈ {14, 15}:
    interval_cases n
    · exact hneg_of_int 12 (by omega) (by decide)
    · exact hneg_of_int 15 (by omega) (by decide)
  · -- d = 9, n = 16:
    have hn16 : n = 16 := by omega
    subst hn16
    exact hneg_of_int 16 (by omega) (by decide)

end InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds
