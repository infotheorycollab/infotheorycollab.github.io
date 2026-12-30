import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.Dual
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Strict Gap for Spatially Independent Channels (Lemma 3, Theorem 2, Corollary 1)

Formalizes Section IV and Appendix B of
*The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast
Erasure Channels With Feedback and Four or More Receivers*:

- Spatially independent reception law `indepLaw` and closed form `pRec (indepLaw ε) S = 1 - ∏ ε_i`
- Explicit critical vertex `rStar` for `K = 4` and `0 < ε_1 < ε_2 ≤ ε_3 ≤ ε_4 < 1`
- **Lemma 3 (analytic part)**: `rStar_pos`, `rStar_tight_four`, `rStar_unique_four`,
  `rStar_ratio_rel`, `rVec_2_formula`
- **Theorem 2**: `gap_identity`, `gap_pos`, `theorem_gap_scale_bounds`, `theorem_gap_open_cone`
- **Corollary 1**: `corollary_K_ge_4_strict_subset`, `corollary_K_ge_4_open_cone_pos`
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

/-! ### Spatially Independent Reception Law -/

section SpatiallyIndependent

variable {K : ℕ}

/-- Spatially independent memoryless reception law with erasure probabilities `ε_k ∈ (0, 1)`. -/
noncomputable def indepLaw (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) : ReceptionLaw K where
  pmf := fun S => (∏ i ∈ S, (1 - ε i)) * (∏ i ∈ Finset.univ \ S, ε i)
  nonneg := fun S =>
    mul_nonneg
      (Finset.prod_nonneg fun i _ => by linarith [h1 i])
      (Finset.prod_nonneg fun i _ => le_of_lt (h0 i))
  sum_one := by
    have h := Finset.prod_add (fun i : Fin K => 1 - ε i) (fun i : Fin K => ε i) Finset.univ
    have h1' : ∏ i ∈ (Finset.univ : Finset (Fin K)), ((1 - ε i) + ε i) = 1 := by simp
    rw [h1', Finset.powerset_univ] at h
    exact h.symm

lemma pRec_indepLaw (ε : Fin K → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1)
    (S : Finset (Fin K)) :
    pRec (indepLaw ε h0 h1) S = 1 - ∏ i ∈ S, ε i := by
  have hcompl :
      1 - pRec (indepLaw ε h0 h1) S =
      ∑ E ∈ (Finset.univ \ S).powerset, (indepLaw ε h0 h1).pmf E := by
    rw [← (indepLaw ε h0 h1).sum_one]
    unfold pRec
    rw [← Finset.sum_sub_distrib]
    have hfilt :
        ∑ E : Finset (Fin K),
          ((indepLaw ε h0 h1).pmf E - if (E ∩ S).Nonempty then (indepLaw ε h0 h1).pmf E else 0) =
        ∑ E ∈ Finset.univ.filter (fun E => E ⊆ Finset.univ \ S), (indepLaw ε h0 h1).pmf E := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun E _ => ?_
      have hiff : ¬(E ∩ S).Nonempty ↔ E ⊆ Finset.univ \ S := by
        rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty,
          Finset.subset_sdiff]
        simp
      by_cases h : (E ∩ S).Nonempty
      · have h' : ¬(E ⊆ Finset.univ \ S) := fun hc => hiff.mpr hc h
        simp [h, h']
      · have h' : E ⊆ Finset.univ \ S := hiff.mp h
        simp [h, h']
    rw [hfilt]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext E; simp
  have hprod :
      ∑ E ∈ (Finset.univ \ S).powerset, (indepLaw ε h0 h1).pmf E = ∏ i ∈ S, ε i := by
    have hsplit : ∀ E ∈ (Finset.univ \ S).powerset,
        (indepLaw ε h0 h1).pmf E =
        (∏ i ∈ S, ε i) * ((∏ i ∈ E, (1 - ε i)) * (∏ i ∈ (Finset.univ \ S) \ E, ε i)) := by
      intro E hE
      have hEsub : E ⊆ Finset.univ \ S := Finset.mem_powerset.mp hE
      have hdisj : Disjoint S ((Finset.univ \ S) \ E) :=
        Finset.disjoint_left.mpr fun x hxS hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hxS
      have hunion : Finset.univ \ E = S ∪ ((Finset.univ \ S) \ E) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hxS : x ∈ S
        · have hxE : x ∉ E := fun h => (Finset.mem_sdiff.mp (hEsub h)).2 hxS
          simp [hxS, hxE]
        · simp [hxS]
      simp only [indepLaw, hunion, Finset.prod_union hdisj]
      ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
    have hsum := Finset.prod_add (fun i : Fin K => 1 - ε i) (fun i : Fin K => ε i) (Finset.univ \ S)
    have h1' : ∏ i ∈ (Finset.univ \ S), ((1 - ε i) + ε i) = 1 := by simp
    rw [h1'] at hsum
    rw [← hsum, mul_one]
  linarith

private lemma prod_le_one_of_pos_lt_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i, 0 < f i) (h1 : ∀ i, f i < 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hpos : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i _ => le_of_lt (h0 i)
    nlinarith [h0 a, h1 a]

lemma pRec_indepLaw_pos (ε : Fin K → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1)
    {S : Finset (Fin K)} (hS : S.Nonempty) : 0 < pRec (indepLaw ε h0 h1) S := by
  rw [pRec_indepLaw]
  have hlt : ∏ i ∈ S, ε i < 1 := by
    obtain ⟨i₀, hi₀⟩ := hS
    have hsplit : ∏ i ∈ S, ε i = ε i₀ * ∏ i ∈ S.erase i₀, ε i := by
      rw [← Finset.prod_insert (Finset.notMem_erase i₀ S), Finset.insert_erase hi₀]
    rw [hsplit]
    have h1' : ∏ i ∈ S.erase i₀, ε i ≤ 1 := prod_le_one_of_pos_lt_one _ ε h0 h1
    have h2' : 0 < ε i₀ := h0 i₀
    have h3' : ε i₀ < 1 := h1 i₀
    nlinarith
  linarith

lemma pRec_indepLaw_strictMono (ε : Fin K → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1)
    {S T : Finset (Fin K)} (hST : S ⊂ T) :
    pRec (indepLaw ε h0 h1) S < pRec (indepLaw ε h0 h1) T := by
  rw [pRec_indepLaw, pRec_indepLaw]
  have hsub : S ⊆ T := hST.subset
  have hne : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr (fun hTS =>
    (Finset.ssubset_iff_subset_ne.mp hST).2 (Finset.Subset.antisymm hsub hTS))
  have hsplit : ∏ i ∈ T, ε i = (∏ i ∈ S, ε i) * (∏ i ∈ T \ S, ε i) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  rw [hsplit]
  have hSpos : 0 < ∏ i ∈ S, ε i := Finset.prod_pos fun i _ => h0 i
  have hdiff_lt : ∏ i ∈ T \ S, ε i < 1 := by
    obtain ⟨i₀, hi₀⟩ := hne
    have hsp : ∏ i ∈ T \ S, ε i = ε i₀ * ∏ i ∈ (T \ S).erase i₀, ε i := by
      rw [← Finset.prod_insert (Finset.notMem_erase i₀ (T \ S)), Finset.insert_erase hi₀]
    rw [hsp]
    have hle : ∏ i ∈ (T \ S).erase i₀, ε i ≤ 1 := prod_le_one_of_pos_lt_one _ ε h0 h1
    nlinarith [h0 i₀, h1 i₀]
  nlinarith

lemma marginal4_indepLaw {K : ℕ} (hK : 4 ≤ K) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    marginal4 hK (indepLaw ε h0 h1) =
      indepLaw (fun i : Fin 4 => ε (embed4 hK i)) (fun i => h0 _) (fun i => h1 _) := by
  have hpmf : ∀ S : Finset (Fin 4),
      (marginal4 hK (indepLaw ε h0 h1)).pmf S =
      (indepLaw (fun i : Fin 4 => ε (embed4 hK i)) (fun i => h0 _) (fun i => h1 _)).pmf S := by
    intro S
    unfold marginal4 ProbDist.map indepLaw
    dsimp only
    let C : Finset (Fin K) := Finset.univ.image (embed4 hK)
    let SC : Finset (Fin K) := S.image (embed4 hK)
    -- Every `E` with `proj4 hK E = S` has `E = SC ∪ F` for a unique `F ⊆ univ \ C`.
    have hbij :
        ∑ E : Finset (Fin K),
          (if proj4 hK E = S then (∏ i ∈ E, (1 - ε i)) * (∏ i ∈ Finset.univ \ E, ε i) else 0) =
        ∑ F ∈ (Finset.univ \ C).powerset,
          (∏ i ∈ SC ∪ F, (1 - ε i)) * (∏ i ∈ Finset.univ \ (SC ∪ F), ε i) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun E _ => E \ C) ?_ ?_ ?_ ?_
      · intro E _; exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ E) (Finset.Subset.refl C))
      · intro E₁ hE₁ E₂ hE₂ hEq
        have h1' : proj4 hK E₁ = S := (Finset.mem_filter.mp hE₁).2
        have h2' : proj4 hK E₂ = S := (Finset.mem_filter.mp hE₂).2
        ext x
        by_cases hxC : x ∈ C
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxC
          have hi1 : embed4 hK i ∈ E₁ ↔ i ∈ S := by rw [← h1']; simp [proj4]
          have hi2 : embed4 hK i ∈ E₂ ↔ i ∈ S := by rw [← h2']; simp [proj4]
          rw [hi1, hi2]
        · have hx1 : x ∈ E₁ ↔ x ∈ E₁ \ C := by simp [hxC]
          have hx2 : x ∈ E₂ ↔ x ∈ E₂ \ C := by simp [hxC]
          rw [hx1, hx2, hEq]
      · intro F hF
        have hFsub : F ⊆ Finset.univ \ C := Finset.mem_powerset.mp hF
        refine ⟨SC ∪ F, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          simp only [proj4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro (hSC | hFmem)
            · obtain ⟨j, hjS, hEq⟩ := Finset.mem_image.mp hSC
              exact (embed4_injective hK hEq) ▸ hjS
            · exfalso
              exact (Finset.mem_sdiff.mp (hFsub hFmem)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          · intro hiS
            exact Or.inl (Finset.mem_image_of_mem _ hiS)
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hSC | hFmem, hxC⟩
            · exfalso
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hSC
              exact hxC (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            · exact hFmem
          · intro hxF
            exact ⟨Or.inr hxF, (Finset.mem_sdiff.mp (hFsub hxF)).2⟩
      · intro E hE
        have hE' : proj4 hK E = S := (Finset.mem_filter.mp hE).2
        have hEq : E = SC ∪ (E \ C) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          by_cases hxC : x ∈ C
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxC
            have hi : embed4 hK i ∈ E ↔ i ∈ S := by rw [← hE']; simp [proj4]
            have hSCi : embed4 hK i ∈ SC ↔ i ∈ S := by
              simp only [SC, Finset.mem_image]
              exact ⟨fun ⟨j, hj, h⟩ => embed4_injective hK h ▸ hj, fun h => ⟨i, h, rfl⟩⟩
            simp [hxC, hi, hSCi]
          · have hxSC : x ∉ SC := fun h => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
              exact hxC (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            simp [hxC, hxSC]
        rw [← hEq]
    trans (∑ F ∈ (Finset.univ \ C).powerset,
      (∏ i ∈ SC ∪ F, (1 - ε i)) * (∏ i ∈ Finset.univ \ (SC ∪ F), ε i))
    · refine Eq.trans ?_ hbij
      refine Finset.sum_congr rfl fun E _ => by split_ifs <;> rfl
    have hfactor : ∀ F ∈ (Finset.univ \ C).powerset,
        (∏ i ∈ SC ∪ F, (1 - ε i)) * (∏ i ∈ Finset.univ \ (SC ∪ F), ε i) =
        ((∏ i ∈ S, (1 - ε (embed4 hK i))) * (∏ i ∈ Finset.univ \ S, ε (embed4 hK i))) *
        ((∏ i ∈ F, (1 - ε i)) * (∏ i ∈ (Finset.univ \ C) \ F, ε i)) := by
      intro F hF
      have hFsub : F ⊆ Finset.univ \ C := Finset.mem_powerset.mp hF
      have hdisj1 : Disjoint SC F := by
        rw [Finset.disjoint_left]
        intro x hxSC hxF
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxSC
        exact (Finset.mem_sdiff.mp (hFsub hxF)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hdisj2 : Disjoint ((Finset.univ \ S).image (embed4 hK)) ((Finset.univ \ C) \ F) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hcompl_eq : Finset.univ \ (SC ∪ F) =
          (Finset.univ \ S).image (embed4 hK) ∪ ((Finset.univ \ C) \ F) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
        by_cases hxC : x ∈ C
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxC
          have hxF : embed4 hK i ∉ F := fun h => (Finset.mem_sdiff.mp (hFsub h)).2 hxC
          have hSCi : embed4 hK i ∈ SC ↔ i ∈ S := by
            simp only [SC, Finset.mem_image]
            exact ⟨fun ⟨j, hj, h⟩ => embed4_injective hK h ▸ hj, fun h => ⟨i, h, rfl⟩⟩
          have hCSi : embed4 hK i ∈ (Finset.univ \ S).image (embed4 hK) ↔ i ∉ S := by
            simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact ⟨fun ⟨j, hj, h⟩ => embed4_injective hK h ▸ hj, fun h => ⟨i, h, rfl⟩⟩
          simp [hxC, hxF, hSCi, hCSi]
        · have hxSC : x ∉ SC := fun h => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
            exact hxC (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          have hxCS : x ∉ (Finset.univ \ S).image (embed4 hK) := fun h => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
            exact hxC (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          simp [hxC, hxSC, hxCS]
      rw [Finset.prod_union hdisj1, hcompl_eq, Finset.prod_union hdisj2]
      rw [Finset.prod_image (fun a _ b _ h => embed4_injective hK h),
          Finset.prod_image (fun a _ b _ h => embed4_injective hK h)]
      ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    have hsum := Finset.prod_add (fun i : Fin K => 1 - ε i) (fun i : Fin K => ε i) (Finset.univ \ C)
    have h1' : ∏ i ∈ (Finset.univ \ C), ((1 - ε i) + ε i) = 1 := by simp
    rw [h1'] at hsum
    rw [← hsum, mul_one]
  cases hA : marginal4 hK (indepLaw ε h0 h1) with
  | mk p1 _ _ =>
    cases hB : indepLaw (fun i : Fin 4 => ε (embed4 hK i)) (fun i => h0 _) (fun i => h1 _) with
    | mk p2 _ _ =>
      congr 1; funext S
      have := hpmf S; rw [hA, hB] at this; exact this

end SpatiallyIndependent

/-! ### Critical Vertex `R*` and Lemma 3 (Analytic Part) -/

section CriticalVertex

/-- Critical permutations `π_A = (2, 1, 3, 4)` and `π_B = (3, 1, 2, 4)` (0-indexed). -/
def piA4 : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1

def piB4 : Equiv.Perm (Fin 4) := (Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap (0 : Fin 4) 2)

lemma piA4_vals : piA4 0 = 1 ∧ piA4 1 = 0 ∧ piA4 2 = 2 ∧ piA4 3 = 3 := by decide
lemma piB4_vals : piB4 0 = 2 ∧ piB4 1 = 0 ∧ piB4 2 = 1 ∧ piB4 3 = 3 := by decide

noncomputable def rVec0 (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) : ℝ :=
  ε 1 * (1 - ε 0) * pRec (indepLaw ε h0 h1) {0, 2}

noncomputable def rVec1 (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) : ℝ :=
  ε 0 * (1 - ε 1) * pRec (indepLaw ε h0 h1) {1, 2}

noncomputable def rVec2 (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) : ℝ :=
  let P := indepLaw ε h0 h1
  (rVec1 ε h0 h1 * (1 / pRec P {1} - 1 / pRec P {1, 2}) +
   rVec0 ε h0 h1 * (1 / pRec P {0, 1} - 1 / pRec P {0, 1, 2})) /
  (1 / pRec P {2} - 1 / pRec P {0, 1, 2})

noncomputable def rVec3 (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) : ℝ :=
  let P := indepLaw ε h0 h1
  (rVec2 ε h0 h1 * (1 / pRec P {0, 1, 2} - 1 / pRec P Finset.univ) +
   rVec1 ε h0 h1 * (1 / pRec P {1} - 1 / pRec P {1, 3}) +
   rVec0 ε h0 h1 * (1 / pRec P {0, 1} - 1 / pRec P {0, 1, 3})) /
  (1 / pRec P {3} - 1 / pRec P Finset.univ)

/-- Unnormalized critical ray `r` of Appendix B for `K = 4`. -/
noncomputable def rVec (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) : Fin 4 → ℝ
  | 0 => rVec0 ε h0 h1
  | 1 => rVec1 ε h0 h1
  | 2 => rVec2 ε h0 h1
  | 3 => rVec3 ε h0 h1

/-- Normalized critical vertex `R* = r / (a_{π_A} · r)`. -/
noncomputable def rStar (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) : Fin 4 → ℝ :=
  fun k => rVec ε h0 h1 k / permDot (indepLaw ε h0 h1) piA4 (rVec ε h0 h1)

private lemma inv_sub_inv_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < 1 / a - 1 / b := by
  have hb : 0 < b := lt_trans ha hab
  have heq : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp [ne_of_gt ha, ne_of_gt hb]
  rw [heq]
  exact div_pos (by linarith) (mul_pos ha hb)

lemma rVec0_pos (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    0 < rVec0 ε h0 h1 :=
  mul_pos (mul_pos (h0 1) (by linarith [h1 0])) (pRec_indepLaw_pos ε h0 h1 (by simp))

lemma rVec1_pos (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    0 < rVec1 ε h0 h1 :=
  mul_pos (mul_pos (h0 0) (by linarith [h1 1])) (pRec_indepLaw_pos ε h0 h1 (by simp))

lemma rVec2_pos (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    0 < rVec2 ε h0 h1 := by
  have hp1 : 0 < pRec (indepLaw ε h0 h1) {1} := pRec_indepLaw_pos ε h0 h1 (by simp)
  have hp2 : 0 < pRec (indepLaw ε h0 h1) {2} := pRec_indepLaw_pos ε h0 h1 (by simp)
  have hp01 : 0 < pRec (indepLaw ε h0 h1) {0, 1} := pRec_indepLaw_pos ε h0 h1 (by simp)
  have hss1 : ({1} : Finset (Fin 4)) ⊂ {1, 2} := by decide
  have hss2 : ({0, 1} : Finset (Fin 4)) ⊂ {0, 1, 2} := by decide
  have hss3 : ({2} : Finset (Fin 4)) ⊂ {0, 1, 2} := by decide
  exact div_pos
    (add_pos
      (mul_pos (rVec1_pos ε h0 h1) (inv_sub_inv_pos hp1 (pRec_indepLaw_strictMono ε h0 h1 hss1)))
      (mul_pos (rVec0_pos ε h0 h1) (inv_sub_inv_pos hp01 (pRec_indepLaw_strictMono ε h0 h1 hss2))))
    (inv_sub_inv_pos hp2 (pRec_indepLaw_strictMono ε h0 h1 hss3))

lemma rVec3_pos (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    0 < rVec3 ε h0 h1 := by
  have hp1 : 0 < pRec (indepLaw ε h0 h1) {1} := pRec_indepLaw_pos ε h0 h1 (by simp)
  have hp3 : 0 < pRec (indepLaw ε h0 h1) {3} := pRec_indepLaw_pos ε h0 h1 (by simp)
  have hp01 : 0 < pRec (indepLaw ε h0 h1) {0, 1} := pRec_indepLaw_pos ε h0 h1 (by simp)
  have hp012 : 0 < pRec (indepLaw ε h0 h1) {0, 1, 2} := pRec_indepLaw_pos ε h0 h1 (by simp)
  have hss4 : ({0, 1, 2} : Finset (Fin 4)) ⊂ Finset.univ := by decide
  have hss5 : ({1} : Finset (Fin 4)) ⊂ {1, 3} := by decide
  have hss6 : ({0, 1} : Finset (Fin 4)) ⊂ {0, 1, 3} := by decide
  have hss7 : ({3} : Finset (Fin 4)) ⊂ Finset.univ := by decide
  exact div_pos
    (add_pos
      (add_pos
        (mul_pos (rVec2_pos ε h0 h1) (inv_sub_inv_pos hp012 (pRec_indepLaw_strictMono ε h0 h1 hss4)))
        (mul_pos (rVec1_pos ε h0 h1) (inv_sub_inv_pos hp1 (pRec_indepLaw_strictMono ε h0 h1 hss5))))
      (mul_pos (rVec0_pos ε h0 h1) (inv_sub_inv_pos hp01 (pRec_indepLaw_strictMono ε h0 h1 hss6))))
    (inv_sub_inv_pos hp3 (pRec_indepLaw_strictMono ε h0 h1 hss7))

lemma rVec_pos (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (k : Fin 4) :
    0 < rVec ε h0 h1 k := by
  match k with
  | 0 => exact rVec0_pos ε h0 h1
  | 1 => exact rVec1_pos ε h0 h1
  | 2 => exact rVec2_pos ε h0 h1
  | 3 => exact rVec3_pos ε h0 h1

private lemma permDot_piA4 (P : ReceptionLaw 4) (R : Fin 4 → ℝ) :
    permDot P piA4 R =
      R 1 / pRec P {1} + R 0 / pRec P {0, 1} + R 2 / pRec P {0, 1, 2} + R 3 / pRec P Finset.univ := by
  unfold permDot; rw [Fin.sum_univ_four]
  have s0 : (Finset.Iic (0 : Fin 4)).image piA4 = {1} := by decide
  have s1 : (Finset.Iic (1 : Fin 4)).image piA4 = {0, 1} := by decide
  have s2 : (Finset.Iic (2 : Fin 4)).image piA4 = {0, 1, 2} := by decide
  have s3 : (Finset.Iic (3 : Fin 4)).image piA4 = Finset.univ := by decide
  rcases piA4_vals with ⟨v0, v1, v2, v3⟩
  rw [s0, s1, s2, s3, v0, v1, v2, v3]

private lemma permDot_piB4 (P : ReceptionLaw 4) (R : Fin 4 → ℝ) :
    permDot P piB4 R =
      R 2 / pRec P {2} + R 0 / pRec P {0, 2} + R 1 / pRec P {0, 1, 2} + R 3 / pRec P Finset.univ := by
  unfold permDot; rw [Fin.sum_univ_four]
  have s0 : (Finset.Iic (0 : Fin 4)).image piB4 = {2} := by decide
  have s1 : (Finset.Iic (1 : Fin 4)).image piB4 = {0, 2} := by decide
  have s2 : (Finset.Iic (2 : Fin 4)).image piB4 = {0, 1, 2} := by decide
  have s3 : (Finset.Iic (3 : Fin 4)).image piB4 = Finset.univ := by decide
  rcases piB4_vals with ⟨v0, v1, v2, v3⟩
  rw [s0, s1, s2, s3, v0, v1, v2, v3]

private lemma permDot_piC4 (P : ReceptionLaw 4) (R : Fin 4 → ℝ) :
    permDot P piC4 R =
      R 2 / pRec P {2} + R 1 / pRec P {1, 2} + R 0 / pRec P {0, 1, 2} + R 3 / pRec P Finset.univ := by
  unfold permDot; rw [Fin.sum_univ_four]
  have s0 : (Finset.Iic (0 : Fin 4)).image piC4 = {2} := by decide
  have s1 : (Finset.Iic (1 : Fin 4)).image piC4 = {1, 2} := by decide
  have s2 : (Finset.Iic (2 : Fin 4)).image piC4 = {0, 1, 2} := by decide
  have s3 : (Finset.Iic (3 : Fin 4)).image piC4 = Finset.univ := by decide
  rcases piC4_vals with ⟨v0, v1, v2, v3⟩
  rw [s0, s1, s2, s3, v0, v1, v2, v3]

private lemma permDot_piD4 (P : ReceptionLaw 4) (R : Fin 4 → ℝ) :
    permDot P piD4 R =
      R 3 / pRec P {3} + R 1 / pRec P {1, 3} + R 0 / pRec P {0, 1, 3} + R 2 / pRec P Finset.univ := by
  unfold permDot; rw [Fin.sum_univ_four]
  have s0 : (Finset.Iic (0 : Fin 4)).image piD4 = {3} := by decide
  have s1 : (Finset.Iic (1 : Fin 4)).image piD4 = {1, 3} := by decide
  have s2 : (Finset.Iic (2 : Fin 4)).image piD4 = {0, 1, 3} := by decide
  have s3 : (Finset.Iic (3 : Fin 4)).image piD4 = Finset.univ := by decide
  rcases piD4_vals with ⟨v0, v1, v2, v3⟩
  rw [s0, s1, s2, s3, v0, v1, v2, v3]

lemma permDot_piA4_rVec_pos (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    0 < permDot (indepLaw ε h0 h1) piA4 (rVec ε h0 h1) := by
  rw [permDot_piA4]
  have h1' := div_pos (rVec_pos ε h0 h1 1) (pRec_indepLaw_pos ε h0 h1 (S := {1}) (by decide))
  have h0' := div_pos (rVec_pos ε h0 h1 0) (pRec_indepLaw_pos ε h0 h1 (S := {0, 1}) (by decide))
  have h2' := div_pos (rVec_pos ε h0 h1 2) (pRec_indepLaw_pos ε h0 h1 (S := {0, 1, 2}) (by decide))
  have h3' := div_pos (rVec_pos ε h0 h1 3) (pRec_indepLaw_pos ε h0 h1 (S := Finset.univ) (by decide))
  linarith

/-- **Lemma 3 (`lem:rstar`, analytic part — positivity)**: `R*_k > 0` for all `k`. -/
theorem rStar_pos (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (k : Fin 4) :
    0 < rStar ε h0 h1 k :=
  div_pos (rVec_pos ε h0 h1 k) (permDot_piA4_rVec_pos ε h0 h1)

/-- **Lemma 3 (`lem:rstar`, analytic part — `R_1/R_2` relation)**:
`ε_2 (1 - ε_1) R*_2 p(1, 3) = ε_1 (1 - ε_2) R*_1 p(2, 3)`. -/
theorem rStar_ratio_rel (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    ε 1 * (1 - ε 0) * rStar ε h0 h1 1 * pRec (indepLaw ε h0 h1) {0, 2} =
      ε 0 * (1 - ε 1) * rStar ε h0 h1 0 * pRec (indepLaw ε h0 h1) {1, 2} := by
  unfold rStar rVec rVec0 rVec1; ring

/-- **Lemma 3 (`lem:rstar`, analytic part — explicit `r_3` formula from Appendix B)**:
`r_3 = ε_1 ε_2 (1 - ε_3)^2 Q / (ε_3 p_{12}^2)` with `Q = p_{12} p_{123} + ε_2 (1 - ε_1) p_{13}`. -/
theorem rVec_2_formula (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    rVec ε h0 h1 2 =
      ε 0 * ε 1 * (1 - ε 2)^2 *
        (pRec (indepLaw ε h0 h1) {0, 1} * pRec (indepLaw ε h0 h1) {0, 1, 2} +
          ε 1 * (1 - ε 0) * pRec (indepLaw ε h0 h1) {0, 2}) /
      (ε 2 * (pRec (indepLaw ε h0 h1) {0, 1})^2) := by
  change rVec2 ε h0 h1 = _
  unfold rVec2 rVec1 rVec0; dsimp only
  have hp1 : pRec (indepLaw ε h0 h1) {1} = 1 - ε 1 := by simp [pRec_indepLaw]
  have hp2 : pRec (indepLaw ε h0 h1) {2} = 1 - ε 2 := by simp [pRec_indepLaw]
  have hp01 : pRec (indepLaw ε h0 h1) {0, 1} = 1 - ε 0 * ε 1 := by
    rw [pRec_indepLaw]; simp [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
  have hp02 : pRec (indepLaw ε h0 h1) {0, 2} = 1 - ε 0 * ε 2 := by
    rw [pRec_indepLaw]; simp [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]
  have hp12 : pRec (indepLaw ε h0 h1) {1, 2} = 1 - ε 1 * ε 2 := by
    rw [pRec_indepLaw]; simp [Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
  have hp012 : pRec (indepLaw ε h0 h1) {0, 1, 2} = 1 - ε 0 * ε 1 * ε 2 := by
    rw [pRec_indepLaw]
    have hprod : ∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), ε i = ε 0 * ε 1 * ε 2 := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
    rw [hprod]
  have h1ne : 1 - ε 1 ≠ 0 := by linarith [h1 1]
  have h2ne : 1 - ε 2 ≠ 0 := by linarith [h1 2]
  have h01ne : 1 - ε 0 * ε 1 ≠ 0 := ne_of_gt (by rw [← hp01]; exact pRec_indepLaw_pos ε h0 h1 (by decide))
  have h12ne : 1 - ε 1 * ε 2 ≠ 0 := ne_of_gt (by rw [← hp12]; exact pRec_indepLaw_pos ε h0 h1 (by decide))
  have h012ne : 1 - ε 0 * ε 1 * ε 2 ≠ 0 := ne_of_gt (by rw [← hp012]; exact pRec_indepLaw_pos ε h0 h1 (by decide))
  have he2ne : ε 2 ≠ 0 := ne_of_gt (h0 2)
  have hsub : 1 / (1 - ε 2) - 1 / (1 - ε 0 * ε 1 * ε 2) =
      ε 2 * (1 - ε 0 * ε 1) / ((1 - ε 2) * (1 - ε 0 * ε 1 * ε 2)) := by
    rw [div_sub_div _ _ h2ne h012ne]; ring
  rw [hp1, hp2, hp01, hp02, hp12, hp012, hsub]
  field_simp [h1ne, h2ne, h01ne, h12ne, h012ne, he2ne]
  ring

/-- **Lemma 3 (`lem:rstar`, analytic part — tightness on the four facets)**:
`a_π · R* = 1` for `π ∈ {π_A, π_B, π_C, π_D}`. -/
theorem rStar_tight_four (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    let P := indepLaw ε h0 h1
    permDot P piA4 (rStar ε h0 h1) = 1 ∧
    permDot P piB4 (rStar ε h0 h1) = 1 ∧
    permDot P piC4 (rStar ε h0 h1) = 1 ∧
    permDot P piD4 (rStar ε h0 h1) = 1 := by
  dsimp only
  let P := indepLaw ε h0 h1
  let r := rVec ε h0 h1
  have hApos : permDot P piA4 r ≠ 0 := ne_of_gt (permDot_piA4_rVec_pos ε h0 h1)
  have hscale : ∀ π : Equiv.Perm (Fin 4),
      permDot P π (rStar ε h0 h1) = permDot P π r / permDot P piA4 r := by
    intro π
    unfold permDot
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    change r (π j) / permDot P piA4 r / _ = r (π j) / _ / permDot P piA4 r
    ring
  have hAC : permDot P piC4 r = permDot P piA4 r := by
    rw [permDot_piC4, permDot_piA4]
    have hden : 1 / pRec P {2} - 1 / pRec P {0, 1, 2} ≠ 0 :=
      ne_of_gt (inv_sub_inv_pos (pRec_indepLaw_pos ε h0 h1 (by decide))
        (pRec_indepLaw_strictMono ε h0 h1 (by decide)))
    have hr2_eq : r 2 * (1 / pRec P {2} - 1 / pRec P {0, 1, 2}) =
        r 1 * (1 / pRec P {1} - 1 / pRec P {1, 2}) +
        r 0 * (1 / pRec P {0, 1} - 1 / pRec P {0, 1, 2}) :=
      div_mul_cancel₀ _ hden
    simp only [div_eq_mul_inv, one_div] at hr2_eq ⊢
    linarith
  have hCB : permDot P piB4 r = permDot P piC4 r := by
    rw [permDot_piB4, permDot_piC4]
    have hp02 : pRec P {0, 2} = 1 - ε 0 * ε 2 := by
      rw [pRec_indepLaw]; simp [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]
    have hp12 : pRec P {1, 2} = 1 - ε 1 * ε 2 := by
      rw [pRec_indepLaw]; simp [Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
    have hp012 : pRec P {0, 1, 2} = 1 - ε 0 * ε 1 * ε 2 := by
      rw [pRec_indepLaw]
      have hprod : ∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), ε i = ε 0 * ε 1 * ε 2 := by
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
      rw [hprod]
    have h02ne : pRec P {0, 2} ≠ 0 := ne_of_gt (pRec_indepLaw_pos ε h0 h1 (by decide))
    have h12ne : pRec P {1, 2} ≠ 0 := ne_of_gt (pRec_indepLaw_pos ε h0 h1 (by decide))
    have h012ne : pRec P {0, 1, 2} ≠ 0 := ne_of_gt (pRec_indepLaw_pos ε h0 h1 (by decide))
    have hdiff : r 0 * (1 / pRec P {0, 2} - 1 / pRec P {0, 1, 2}) =
        r 1 * (1 / pRec P {1, 2} - 1 / pRec P {0, 1, 2}) := by
      dsimp only [r, rVec, rVec0, rVec1]
      field_simp [h02ne, h12ne, h012ne]
      rw [hp02, hp12, hp012]
      ring
    simp only [div_eq_mul_inv, one_div] at hdiff ⊢
    linarith
  have hAD : permDot P piD4 r = permDot P piA4 r := by
    rw [permDot_piD4, permDot_piA4]
    have hden : 1 / pRec P {3} - 1 / pRec P Finset.univ ≠ 0 :=
      ne_of_gt (inv_sub_inv_pos (pRec_indepLaw_pos ε h0 h1 (by decide))
        (pRec_indepLaw_strictMono ε h0 h1 (by decide)))
    have hr3_eq : r 3 * (1 / pRec P {3} - 1 / pRec P Finset.univ) =
        r 2 * (1 / pRec P {0, 1, 2} - 1 / pRec P Finset.univ) +
        r 1 * (1 / pRec P {1} - 1 / pRec P {1, 3}) +
        r 0 * (1 / pRec P {0, 1} - 1 / pRec P {0, 1, 3}) :=
      div_mul_cancel₀ _ hden
    simp only [div_eq_mul_inv, one_div] at hr3_eq ⊢
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hscale, div_self hApos]
  · rw [hscale, hCB, hAC, div_self hApos]
  · rw [hscale, hAC, div_self hApos]
  · rw [hscale, hAD, div_self hApos]

/-- **Lemma 3 (`lem:rstar`, analytic part — uniqueness)**: `R*` is the unique solution to the
four facet equations `a_π · R = 1` for `π ∈ {π_A, π_B, π_C, π_D}`. -/
theorem rStar_unique_four (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1)
    {R : Fin 4 → ℝ}
    (hA : permDot (indepLaw ε h0 h1) piA4 R = 1)
    (hB : permDot (indepLaw ε h0 h1) piB4 R = 1)
    (hC : permDot (indepLaw ε h0 h1) piC4 R = 1)
    (hD : permDot (indepLaw ε h0 h1) piD4 R = 1) :
    R = rStar ε h0 h1 := by
  let P := indepLaw ε h0 h1
  let r := rVec ε h0 h1
  have hr0pos : r 0 ≠ 0 := ne_of_gt (rVec_pos ε h0 h1 0)
  let lam := R 0 / r 0
  have hR0 : R 0 = lam * r 0 := by dsimp [lam]; field_simp [hr0pos]
  -- From `hB` and `hC`, deduce `R 1 = lam * r 1`.
  have hR1 : R 1 = lam * r 1 := by
    rw [permDot_piB4] at hB
    rw [permDot_piC4] at hC
    have hdiff : R 0 * (1 / pRec P {0, 2} - 1 / pRec P {0, 1, 2}) =
        R 1 * (1 / pRec P {1, 2} - 1 / pRec P {0, 1, 2}) := by
      simp only [div_eq_mul_inv, one_div] at hB hC ⊢; linarith
    have hp02 : pRec P {0, 2} = 1 - ε 0 * ε 2 := by
      rw [pRec_indepLaw]; simp [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]
    have hp12 : pRec P {1, 2} = 1 - ε 1 * ε 2 := by
      rw [pRec_indepLaw]; simp [Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
    have hp012 : pRec P {0, 1, 2} = 1 - ε 0 * ε 1 * ε 2 := by
      rw [pRec_indepLaw]
      have hprod : ∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), ε i = ε 0 * ε 1 * ε 2 := by
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
      rw [hprod]
    have h02ne : pRec P {0, 2} ≠ 0 := ne_of_gt (pRec_indepLaw_pos ε h0 h1 (by decide))
    have h12ne : pRec P {1, 2} ≠ 0 := ne_of_gt (pRec_indepLaw_pos ε h0 h1 (by decide))
    have h012ne : pRec P {0, 1, 2} ≠ 0 := ne_of_gt (pRec_indepLaw_pos ε h0 h1 (by decide))
    have hden1 : 1 / pRec P {1, 2} - 1 / pRec P {0, 1, 2} ≠ 0 :=
      ne_of_gt (inv_sub_inv_pos (pRec_indepLaw_pos ε h0 h1 (by decide))
        (pRec_indepLaw_strictMono ε h0 h1 (by decide)))
    have hr_diff : r 0 * (1 / pRec P {0, 2} - 1 / pRec P {0, 1, 2}) =
        r 1 * (1 / pRec P {1, 2} - 1 / pRec P {0, 1, 2}) := by
      dsimp only [r, rVec, rVec0, rVec1]
      field_simp [h02ne, h12ne, h012ne]
      rw [hp02, hp12, hp012]; ring
    have hmul : R 1 * (1 / pRec P {1, 2} - 1 / pRec P {0, 1, 2}) =
        (lam * r 1) * (1 / pRec P {1, 2} - 1 / pRec P {0, 1, 2}) := by
      calc
        R 1 * (1 / pRec P {1, 2} - 1 / pRec P {0, 1, 2})
          = (lam * r 0) * (1 / pRec P {0, 2} - 1 / pRec P {0, 1, 2}) := by rw [← hR0, hdiff]
        _ = lam * (r 0 * (1 / pRec P {0, 2} - 1 / pRec P {0, 1, 2})) := by ring
        _ = lam * (r 1 * (1 / pRec P {1, 2} - 1 / pRec P {0, 1, 2})) := by rw [hr_diff]
        _ = (lam * r 1) * (1 / pRec P {1, 2} - 1 / pRec P {0, 1, 2}) := by ring
    exact mul_right_cancel₀ hden1 hmul
  -- From `hA` and `hC`, deduce `R 2 = lam * r 2`.
  have hR2 : R 2 = lam * r 2 := by
    rw [permDot_piA4] at hA
    rw [permDot_piC4] at hC
    have hden2 : 1 / pRec P {2} - 1 / pRec P {0, 1, 2} ≠ 0 :=
      ne_of_gt (inv_sub_inv_pos (pRec_indepLaw_pos ε h0 h1 (by decide))
        (pRec_indepLaw_strictMono ε h0 h1 (by decide)))
    have hr2_eq : r 2 * (1 / pRec P {2} - 1 / pRec P {0, 1, 2}) =
        r 1 * (1 / pRec P {1} - 1 / pRec P {1, 2}) +
        r 0 * (1 / pRec P {0, 1} - 1 / pRec P {0, 1, 2}) :=
      div_mul_cancel₀ _ hden2
    have hmul : R 2 * (1 / pRec P {2} - 1 / pRec P {0, 1, 2}) =
        (lam * r 2) * (1 / pRec P {2} - 1 / pRec P {0, 1, 2}) := by
      have h1' : R 2 * (1 / pRec P {2} - 1 / pRec P {0, 1, 2}) =
          R 1 * (1 / pRec P {1} - 1 / pRec P {1, 2}) +
          R 0 * (1 / pRec P {0, 1} - 1 / pRec P {0, 1, 2}) := by
        simp only [div_eq_mul_inv, one_div] at hA hC ⊢; linarith
      rw [h1', hR0, hR1]
      linear_combination -lam * hr2_eq
    exact mul_right_cancel₀ hden2 hmul
  -- From `hA` and `hD`, deduce `R 3 = lam * r 3`.
  have hR3 : R 3 = lam * r 3 := by
    rw [permDot_piA4] at hA
    rw [permDot_piD4] at hD
    have hden3 : 1 / pRec P {3} - 1 / pRec P Finset.univ ≠ 0 :=
      ne_of_gt (inv_sub_inv_pos (pRec_indepLaw_pos ε h0 h1 (by decide))
        (pRec_indepLaw_strictMono ε h0 h1 (by decide)))
    have hr3_eq : r 3 * (1 / pRec P {3} - 1 / pRec P Finset.univ) =
        r 2 * (1 / pRec P {0, 1, 2} - 1 / pRec P Finset.univ) +
        r 1 * (1 / pRec P {1} - 1 / pRec P {1, 3}) +
        r 0 * (1 / pRec P {0, 1} - 1 / pRec P {0, 1, 3}) :=
      div_mul_cancel₀ _ hden3
    have hmul : R 3 * (1 / pRec P {3} - 1 / pRec P Finset.univ) =
        (lam * r 3) * (1 / pRec P {3} - 1 / pRec P Finset.univ) := by
      have h1' : R 3 * (1 / pRec P {3} - 1 / pRec P Finset.univ) =
          R 2 * (1 / pRec P {0, 1, 2} - 1 / pRec P Finset.univ) +
          R 1 * (1 / pRec P {1} - 1 / pRec P {1, 3}) +
          R 0 * (1 / pRec P {0, 1} - 1 / pRec P {0, 1, 3}) := by
        simp only [div_eq_mul_inv, one_div] at hA hD ⊢; linarith
      rw [h1', hR0, hR1, hR2]
      linear_combination -lam * hr3_eq
    exact mul_right_cancel₀ hden3 hmul
  -- Finally `hA` determines `lam = 1 / permDot P piA4 r`.
  have hReq : R = fun k => lam * r k := by
    funext k; fin_cases k <;> assumption
  have hlam : lam = 1 / permDot P piA4 r := by
    have hApos : permDot P piA4 r ≠ 0 := ne_of_gt (permDot_piA4_rVec_pos ε h0 h1)
    have hdot : permDot P piA4 R = lam * permDot P piA4 r := by
      rw [hReq]; unfold permDot; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdot] at hA
    field_simp [hApos]; linarith
  funext k
  rw [hReq, hlam]
  unfold rStar; ring

end CriticalVertex

/-! ### Theorem 2: Closed-Form Gap, Strict Suboptimality, and Open Cone -/

section Theorem2AndCorollary1

/-- Closed-form gap `g(ε)` from Theorem 2, eq. (10). -/
noncomputable def gapVal (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) : ℝ :=
  let P := indepLaw ε h0 h1
  (ε 0 * (1 - ε 1) * (ε 2)^2 * ε 3 * (1 - ε 3) * (ε 1 - ε 0)) /
    (pRec P Finset.univ * D4 P * pRec P {0, 2} * pRec P {0, 2, 3}) * rStar ε h0 h1 0

/-- **Theorem 2 (`thm:gap`, eq. (10))**: Closed-form gap identity `γ · R* - 1 = g(ε)`. -/
theorem gap_identity (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) :
    let P := indepLaw ε h0 h1
    ∑ k : Fin 4, gamma4 P k * rStar ε h0 h1 k - 1 = gapVal ε h0 h1 := by
  dsimp only
  let P := indepLaw ε h0 h1
  have hp2 : 0 < pRec P {2} := pRec_indepLaw_pos ε h0 h1 (by decide)
  have hp3 : 0 < pRec P {3} := pRec_indepLaw_pos ε h0 h1 (by decide)
  have hdecomp := theorem_dual_decomp P hp2 hp3 (rStar ε h0 h1)
  rcases rStar_tight_four ε h0 h1 with ⟨_, _, hC, hD⟩
  rw [hC, hD] at hdecomp
  have hrel := rStar_ratio_rel ε h0 h1
  have hP0 : (indepLaw ε h0 h1).pmf {0} = (1 - ε 0) * ε 1 * ε 2 * ε 3 := by
    simp only [indepLaw]
    have hcompl : (Finset.univ \ ({0} : Finset (Fin 4))) = {1, 2, 3} := by decide
    rw [hcompl, Finset.prod_singleton]
    have hprod : ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), ε i = ε 1 * ε 2 * ε 3 := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
    rw [hprod]; ring
  have hP1 : (indepLaw ε h0 h1).pmf {1} = ε 0 * (1 - ε 1) * ε 2 * ε 3 := by
    simp only [indepLaw]
    have hcompl : (Finset.univ \ ({1} : Finset (Fin 4))) = {0, 2, 3} := by decide
    rw [hcompl, Finset.prod_singleton]
    have hprod : ∏ i ∈ ({0, 2, 3} : Finset (Fin 4)), ε i = ε 0 * ε 2 * ε 3 := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
    rw [hprod]; ring
  have hp02 : pRec (indepLaw ε h0 h1) {0, 2} = 1 - ε 0 * ε 2 := by
    rw [pRec_indepLaw]; simp [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]
  have hp12 : pRec (indepLaw ε h0 h1) {1, 2} = 1 - ε 1 * ε 2 := by
    rw [pRec_indepLaw]; simp [Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
  have hp023 : pRec (indepLaw ε h0 h1) {0, 2, 3} = 1 - ε 0 * ε 2 * ε 3 := by
    rw [pRec_indepLaw]
    have hprod : ∏ i ∈ ({0, 2, 3} : Finset (Fin 4)), ε i = ε 0 * ε 2 * ε 3 := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
    rw [hprod]
  have hp123 : pRec (indepLaw ε h0 h1) {1, 2, 3} = 1 - ε 1 * ε 2 * ε 3 := by
    rw [pRec_indepLaw]
    have hprod : ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), ε i = ε 1 * ε 2 * ε 3 := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
    rw [hprod]
  have hUne : pRec (indepLaw ε h0 h1) Finset.univ ≠ 0 := ne_of_gt (pRec_indepLaw_pos ε h0 h1 (by decide))
  have hDne : D4 (indepLaw ε h0 h1) ≠ 0 := ne_of_gt (D4_pos (indepLaw ε h0 h1) hp2 hp3)
  have h02ne : pRec (indepLaw ε h0 h1) {0, 2} ≠ 0 := ne_of_gt (pRec_indepLaw_pos ε h0 h1 (by decide))
  have h023ne : pRec (indepLaw ε h0 h1) {0, 2, 3} ≠ 0 := ne_of_gt (pRec_indepLaw_pos ε h0 h1 (by decide))
  have he1ne : ε 1 ≠ 0 := ne_of_gt (h0 1)
  have h1e0ne : 1 - ε 0 ≠ 0 := by linarith [h1 0]
  have hR1eq : rStar ε h0 h1 1 =
      (ε 0 * (1 - ε 1) * pRec (indepLaw ε h0 h1) {1, 2}) /
      (ε 1 * (1 - ε 0) * pRec (indepLaw ε h0 h1) {0, 2}) * rStar ε h0 h1 0 := by
    field_simp [he1ne, h1e0ne, h02ne]
    linear_combination hrel
  rw [hdecomp]
  unfold gapVal
  dsimp only [P]
  rw [hP0, hP1, hR1eq]
  field_simp [hUne, hDne, h02ne, h023ne, he1ne, h1e0ne]
  rw [hp123, hp02, hp12, hp023]
  ring

/-- Positivity of `g(ε)` whenever `0 < ε_1 < ε_2` and `ε ∈ (0, 1)^4`. -/
theorem gap_pos (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (h01 : ε 0 < ε 1) :
    0 < gapVal ε h0 h1 := by
  unfold gapVal
  let P := indepLaw ε h0 h1
  have hp2 : 0 < pRec P {2} := pRec_indepLaw_pos ε h0 h1 (by decide)
  have hp3 : 0 < pRec P {3} := pRec_indepLaw_pos ε h0 h1 (by decide)
  have hnum : 0 < ε 0 * (1 - ε 1) * (ε 2)^2 * ε 3 * (1 - ε 3) * (ε 1 - ε 0) := by
    have := h0 0; have := h0 2; have := h0 3
    have := h1 1; have := h1 3
    positivity
  have hden : 0 < pRec P Finset.univ * D4 P * pRec P {0, 2} * pRec P {0, 2, 3} :=
    mul_pos (mul_pos (mul_pos (pRec_indepLaw_pos ε h0 h1 (by decide)) (D4_pos P hp2 hp3))
      (pRec_indepLaw_pos ε h0 h1 (by decide))) (pRec_indepLaw_pos ε h0 h1 (by decide))
  exact mul_pos (div_pos hnum hden) (rStar_pos ε h0 h1 0)

lemma supScale_mono {K : ℕ} {X Y : Set (Fin K → ℝ)} (hXY : X ⊆ Y)
    {R : Fin K → ℝ} (h0 : (0 : Fin K → ℝ) ∈ X) (hbdd : BddAbove { t : ℝ | (t • R) ∈ Y }) :
    supScale X R ≤ supScale Y R := by
  unfold supScale
  refine csSup_le_csSup hbdd ⟨0, by simpa using h0⟩ fun t ht => hXY ht

lemma zero_mem_peRelaxed {K : ℕ} (P : ReceptionLaw K) : (0 : Fin K → ℝ) ∈ peRelaxed P := by
  refine ⟨fun _ => le_rfl, fun _ => 0, fun _ _ _ => 0,
    fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => rfl, by simp,
    fun _ _ _ _ => by simp, fun _ => by simp, fun _ _ _ _ => by simp⟩

lemma supScale_peRelaxed_le_inv_gamma {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K)
    (hp2 : 0 < pRec P {embed4 hK 2}) (hp3 : 0 < pRec P {embed4 hK 3})
    {R : Fin K → ℝ} (hpos : 0 < ∑ k : Fin K, gammaLift hK P k * R k) :
    supScale (peRelaxed P) R ≤ 1 / (∑ k : Fin K, gammaLift hK P k * R k) := by
  unfold supScale
  refine csSup_le ⟨0, by simpa using zero_mem_peRelaxed P⟩ fun t ht => ?_
  have hvalid := theorem_dual_valid hK P hp2 hp3 ht
  have hlin : ∑ k : Fin K, gammaLift hK P k * (t • R) k =
      t * ∑ k : Fin K, gammaLift hK P k * R k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply]; ring
  rw [hlin] at hvalid
  rw [le_div_iff₀ hpos]
  linarith

lemma permDot_smul {K : ℕ} (P : ReceptionLaw K) (π : Equiv.Perm (Fin K)) (t : ℝ) (R : Fin K → ℝ) :
    permDot P π (t • R) = t * permDot P π R := by
  unfold permDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply]; ring

/-- **Theorem 2 (`thm:gap`, scale bounds and strict suboptimality)**:
Given `h_out : rStar ε h0 h1 ∈ outerBound (indepLaw ε h0 h1)` (the finite certified
20-inequality part of Lemma 3), `t_{PE}(R*) ≤ t_{Λ^rel}(R*) ≤ 1 / (1 + g(ε)) < 1 = t_{𝒞_out}(R*)`. -/
theorem theorem_gap_scale_bounds {ι : Sort*}
    (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (h01 : ε 0 < ε 1)
    (extraFamily : ι → (Finset (Fin 4) → ℝ) →
      (Fin 4 → Finset (Fin 4) → Finset (Fin 4) → ℝ) → Prop)
    (h0_in : (0 : Fin 4 → ℝ) ∈ peInnerBound (indepLaw ε h0 h1) extraFamily)
    (h_out : rStar ε h0 h1 ∈ outerBound (indepLaw ε h0 h1)) :
    let P := indepLaw ε h0 h1
    let R := rStar ε h0 h1
    let g := gapVal ε h0 h1
    supScale (peInnerBound P extraFamily) R ≤ supScale (peRelaxed P) R ∧
    supScale (peRelaxed P) R ≤ 1 / (1 + g) ∧
    1 / (1 + g) < 1 ∧
    supScale (outerBound P) R = 1 := by
  dsimp only
  let P := indepLaw ε h0 h1
  let R := rStar ε h0 h1
  let g := gapVal ε h0 h1
  have hg : 0 < g := gap_pos ε h0 h1 h01
  have hp2 : 0 < pRec P {embed4 (le_refl 4) 2} := pRec_indepLaw_pos ε h0 h1 (Finset.singleton_nonempty _)
  have hp3 : 0 < pRec P {embed4 (le_refl 4) 3} := pRec_indepLaw_pos ε h0 h1 (Finset.singleton_nonempty _)
  have hgamma_eq : ∑ k : Fin 4, gammaLift (le_refl 4) P k * R k = 1 + g := by
    have hid := gap_identity ε h0 h1
    have hmarg : marginal4 (le_refl 4) P = P := by
      have h := marginal4_indepLaw (le_refl 4) ε h0 h1
      simpa [embed4] using h
    have hsum : ∑ k : Fin 4, gammaLift (le_refl 4) P k * R k = ∑ k : Fin 4, gamma4 P k * R k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [gammaLift, k.2, hmarg]
    rw [hsum]; linarith
  have hgamma_pos : 0 < ∑ k : Fin 4, gammaLift (le_refl 4) P k * R k := by linarith
  have hrel_le : supScale (peRelaxed P) R ≤ 1 / (1 + g) := by
    have h := supScale_peRelaxed_le_inv_gamma (le_refl 4) P hp2 hp3 hgamma_pos
    rwa [hgamma_eq] at h
  have hbdd_rel : BddAbove { t : ℝ | (t • R) ∈ peRelaxed P } := by
    refine ⟨1 / (1 + g), fun t ht => ?_⟩
    have hvalid := theorem_dual_valid (le_refl 4) P hp2 hp3 ht
    have hlin : ∑ k : Fin 4, gammaLift (le_refl 4) P k * (t • R) k =
        t * ∑ k : Fin 4, gammaLift (le_refl 4) P k * R k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply]; ring
    rw [hlin, hgamma_eq] at hvalid
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hpe_le : supScale (peInnerBound P extraFamily) R ≤ supScale (peRelaxed P) R :=
    supScale_mono (peInnerBound_subset_peRelaxed P extraFamily) h0_in hbdd_rel
  have hlt1 : 1 / (1 + g) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hout_eq : supScale (outerBound P) R = 1 := by
    unfold supScale
    apply le_antisymm
    · refine csSup_le ⟨1, by simpa using h_out⟩ fun t ht => ?_
      have hA := ht.2 piA4
      rw [permDot_smul, (rStar_tight_four ε h0 h1).1] at hA
      linarith
    · exact le_csSup ⟨1, fun t ht => by
        have hA := ht.2 piA4
        rw [permDot_smul, (rStar_tight_four ε h0 h1).1] at hA
        linarith⟩ (by simpa using h_out)
  exact ⟨hpe_le, hrel_le, hlt1, hout_eq⟩

/-- Helper: on an open neighborhood of any `R₀ ∈ outerBound P` with `γ · R₀ > 1`,
every `R` in the neighborhood with `R ≥ 0` has `t_{Λ^rel}(R) < t_{𝒞_out}(R)`
(and in fact `max_π a_π · R < γ · R`). -/
lemma open_cone_of_strict_gap {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K)
    (hp2 : 0 < pRec P {embed4 hK 2}) (hp3 : 0 < pRec P {embed4 hK 3})
    (hball : ∀ k : Fin K, 0 < pRec P {k})
    {R₀ : Fin K → ℝ} (hR₀_out : R₀ ∈ outerBound P)
    (hR₀_gap : 1 < ∑ k : Fin K, gammaLift hK P k * R₀ k) :
    ∃ U : Set (Fin K → ℝ), IsOpen U ∧ R₀ ∈ U ∧
      (∀ c : ℝ, 0 < c → ∀ R ∈ U,
        (∀ k, 0 ≤ (c • R) k) →
        supScale (peRelaxed P) (c • R) < supScale (outerBound P) (c • R)) := by
  let gCoeff : Fin K → ℝ := gammaLift hK P
  let f : (Fin K → ℝ) → ℝ := fun R =>
    (∑ k : Fin K, gCoeff k * R k) -
      Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin K) => permDot P π R)
  have hg_cont : Continuous (fun R : Fin K → ℝ => ∑ k : Fin K, gCoeff k * R k) := by
    fun_prop
  have hf_cont : Continuous f := by
    have h2 : Continuous (fun R : Fin K → ℝ =>
        Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin K) => permDot P π R)) := by
      have hperm : ∀ π : Equiv.Perm (Fin K), Continuous (fun R : Fin K → ℝ => permDot P π R) := by
        intro π
        let w : Fin K → ℝ := fun j => pRec P ((Finset.Iic j).image π)
        change Continuous (fun R : Fin K → ℝ => ∑ j : Fin K, R (π j) / w j)
        fun_prop
      exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun π _ => hperm π)
    exact hg_cont.sub h2
  let U : Set (Fin K → ℝ) := { R | 0 < f R } ∩ { R | 0 < ∑ k : Fin K, gCoeff k * R k }
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hf_cont).inter (isOpen_lt continuous_const hg_cont)
  have hR₀_in : R₀ ∈ U := by
    refine ⟨?_, hR₀_gap.trans_le' zero_le_one⟩
    change 0 < (∑ k : Fin K, gCoeff k * R₀ k) -
      Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin K) => permDot P π R₀)
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin K) => permDot P π R₀) ≤ 1 := by
      rw [Finset.sup'_le_iff]
      intro π _
      exact hR₀_out.2 π
    have hgap' : 1 < ∑ k : Fin K, gCoeff k * R₀ k := hR₀_gap
    linarith
  refine ⟨U, hU_open, hR₀_in, ?_⟩
  intro c hc R hR hR_nn
  have hR_f : 0 < f R := hR.1
  have hR_g : 0 < ∑ k : Fin K, gammaLift hK P k * R k := hR.2
  -- Show `max_π a_π · (c • R) < γ · (c • R)` and `0 < max_π a_π · (c • R)` (Wait: what if `R = 0`?
  -- Impossible because `0 < ∑ γ_k R_k`).
  let M := Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin K) => permDot P π (c • R))
  have hG : ∑ k : Fin K, gammaLift hK P k * (c • R) k = c * ∑ k : Fin K, gammaLift hK P k * R k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply]; ring
  have hGpos : 0 < ∑ k : Fin K, gammaLift hK P k * (c • R) k := by rw [hG]; exact mul_pos hc hR_g
  have hMlt : M < ∑ k : Fin K, gammaLift hK P k * (c • R) k := by
    have hle : M ≤ c * Finset.univ.sup' Finset.univ_nonempty
        (fun π : Equiv.Perm (Fin K) => permDot P π R) := by
      dsimp only [M]
      rw [Finset.sup'_le_iff]
      intro π _
      rw [permDot_smul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun π : Equiv.Perm (Fin K) => permDot P π R) (Finset.mem_univ π))
        (le_of_lt hc)
    rw [hG]
    dsimp only [f] at hR_f
    nlinarith
  have hMpos : 0 < M := by
    -- Since `∑ γ_k (c • R)_k > 0`, some coordinate `(c • R)_k > 0`, so `permDot P 1 (c • R) > 0`.
    have hex : ∃ k : Fin K, 0 < (c • R) k := by
      by_contra hno
      push_neg at hno
      have hzero : ∀ k, (c • R) k = 0 := fun k => le_antisymm (hno k) (hR_nn k)
      have : ∑ k : Fin K, gammaLift hK P k * (c • R) k = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hzero k, mul_zero]
      linarith
    obtain ⟨k₀, hk₀⟩ := hex
    have hid_pos : 0 < permDot P (1 : Equiv.Perm (Fin K)) (c • R) := by
      unfold permDot
      have hterm : 0 < (c • R) k₀ / pRec P ((Finset.Iic k₀).image (1 : Equiv.Perm (Fin K))) := by
        refine div_pos hk₀ ?_
        have hsub : {k₀} ⊆ (Finset.Iic k₀).image (1 : Equiv.Perm (Fin K)) := by
          simp
        exact lt_of_lt_of_le (hball k₀) (pRec_mono P hsub)
      have hnn : ∀ j : Fin K, 0 ≤ (c • R) j / pRec P ((Finset.Iic j).image (1 : Equiv.Perm (Fin K))) := by
        intro j
        exact div_nonneg (hR_nn j) (pRec_nonneg P _)
      have hge := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ k₀)
      simpa using lt_of_lt_of_le hterm hge
    exact lt_of_lt_of_le hid_pos
      (Finset.le_sup' (fun π : Equiv.Perm (Fin K) => permDot P π (c • R)) (Finset.mem_univ 1))
  -- Now `supScale (peRelaxed P) (c • R) ≤ 1 / G < 1 / M ≤ supScale (outerBound P) (c • R)`.
  have hrel_le := supScale_peRelaxed_le_inv_gamma hK P hp2 hp3 hGpos
  have hout_ge : 1 / M ≤ supScale (outerBound P) (c • R) := by
    unfold supScale
    have hmem : (1 / M) • (c • R) ∈ outerBound P := by
      refine ⟨fun k => mul_nonneg (div_nonneg zero_le_one (le_of_lt hMpos)) (hR_nn k), fun π => ?_⟩
      rw [permDot_smul]
      have hle : permDot P π (c • R) ≤ M :=
        Finset.le_sup' (fun π : Equiv.Perm (Fin K) => permDot P π (c • R)) (Finset.mem_univ π)
      have := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one (le_of_lt hMpos))
      rwa [one_div_mul_cancel (ne_of_gt hMpos)] at this
    have hbdd : BddAbove { t : ℝ | (t • (c • R)) ∈ outerBound P } := by
      refine ⟨1 / M, fun t ht => ?_⟩
      obtain ⟨π₀, _, hπ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun π : Equiv.Perm (Fin K) => permDot P π (c • R))
      have h1 := ht.2 π₀
      rw [permDot_smul, ← hπ₀] at h1
      rw [le_div_iff₀ hMpos]
      exact h1
    exact le_csSup hbdd hmem
  have hinv_lt : 1 / (∑ k : Fin K, gammaLift hK P k * (c • R) k) < 1 / M :=
    one_div_lt_one_div_of_lt hMpos hMlt
  exact lt_of_le_of_lt hrel_le (lt_of_lt_of_le hinv_lt hout_ge)

private lemma marginal4_refl (P : ReceptionLaw 4) : marginal4 (le_refl 4) P = P := by
  have hproj : proj4 (le_refl 4) = id := by
    funext S; ext i
    change i ∈ Finset.univ.filter (fun j : Fin 4 => embed4 (le_refl 4) j ∈ S) ↔ i ∈ S
    rw [Finset.mem_filter]
    simp [embed4]
  cases h : marginal4 (le_refl 4) P with
  | mk p1 _ _ =>
    cases P with
    | mk p2 _ _ =>
      congr 1; funext S
      have h1 : (marginal4 (le_refl 4) ⟨p2, ‹_›, ‹_›⟩).pmf S = p2 S := by
        unfold marginal4 ProbDist.map; dsimp only; rw [hproj]
        rw [Finset.sum_eq_single S]
        · simp
        · intro E _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ S) hm
      rw [h] at h1; exact h1

private lemma isOpen_pos_orthant {K : ℕ} :
    IsOpen { R : Fin K → ℝ | ∀ k : Fin K, 0 < R k } := by
  have hEq : { R : Fin K → ℝ | ∀ k : Fin K, 0 < R k } =
      ⋂ k : Fin K, { R : Fin K → ℝ | 0 < R k } := by
    ext R; simp
  rw [hEq]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)

private lemma open_cone_pos_of_strict_gap {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K)
    (hp2 : 0 < pRec P {embed4 hK 2}) (hp3 : 0 < pRec P {embed4 hK 3})
    (hball : ∀ k : Fin K, 0 < pRec P {k})
    {R₀ : Fin K → ℝ} (hR₀_pos : ∀ k, 0 < R₀ k) (hR₀_out : R₀ ∈ outerBound P)
    (hR₀_gap : 1 < ∑ k : Fin K, gammaLift hK P k * R₀ k) :
    ∃ U : Set (Fin K → ℝ), IsOpen U ∧ R₀ ∈ U ∧
      ∀ c : ℝ, 0 < c → ∀ R ∈ U, (∀ k, 0 < (c • R) k) ∧
        supScale (peRelaxed P) (c • R) < supScale (outerBound P) (c • R) := by
  obtain ⟨U₁, hU₁_open, hR₀_U₁, hU₁_prop⟩ :=
    open_cone_of_strict_gap hK P hp2 hp3 hball hR₀_out hR₀_gap
  refine ⟨U₁ ∩ { R : Fin K → ℝ | ∀ k : Fin K, 0 < R k },
    hU₁_open.inter isOpen_pos_orthant, ⟨hR₀_U₁, hR₀_pos⟩, ?_⟩
  intro c hc R ⟨hRU₁, hRpos⟩
  have hpos : ∀ k, 0 < (c • R) k := fun k => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc (hRpos k)
  exact ⟨hpos, hU₁_prop c hc R hRU₁ (fun k => le_of_lt (hpos k))⟩

private lemma gammaLift_refl_sum (h4 : 4 ≤ 4) (P : ReceptionLaw 4) (R : Fin 4 → ℝ) :
    ∑ k : Fin 4, gammaLift h4 P k * R k = ∑ k : Fin 4, gamma4 P k * R k := by
  have hmarg : marginal4 h4 P = P := marginal4_refl P
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [gammaLift, k.2, hmarg]

/-- **Theorem 2 (`thm:gap`, open cone)**: Positive deficiency holds on an open cone of rate
directions around `R*`. -/
theorem theorem_gap_open_cone
    (ε : Fin 4 → ℝ) (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (h01 : ε 0 < ε 1)
    (h_out : rStar ε h0 h1 ∈ outerBound (indepLaw ε h0 h1)) :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ rStar ε h0 h1 ∈ U ∧
      ∀ c : ℝ, 0 < c → ∀ R ∈ U, (∀ k, 0 < (c • R) k) ∧
        supScale (peRelaxed (indepLaw ε h0 h1)) (c • R) <
          supScale (outerBound (indepLaw ε h0 h1)) (c • R) := by
  have h4 : 4 ≤ 4 := le_rfl
  have hgap : 1 < ∑ k : Fin 4,
      gammaLift h4 (indepLaw ε h0 h1) k * rStar ε h0 h1 k := by
    rw [gammaLift_refl_sum]
    have hid := gap_identity ε h0 h1
    have hg := gap_pos ε h0 h1 h01
    linarith
  exact open_cone_pos_of_strict_gap h4 (indepLaw ε h0 h1)
    (pRec_indepLaw_pos ε h0 h1 (Finset.singleton_nonempty _))
    (pRec_indepLaw_pos ε h0 h1 (Finset.singleton_nonempty _))
    (fun k => pRec_indepLaw_pos ε h0 h1 (Finset.singleton_nonempty k))
    (fun k => rStar_pos ε h0 h1 k) h_out hgap

/-- Embedding a four-receiver rate vector `R` into `Fin K → ℝ` by zero-padding outside `C`. -/
def pad4 {K : ℕ} (hK : 4 ≤ K) (R : Fin 4 → ℝ) : Fin K → ℝ :=
  fun k => if hk : k.1 < 4 then R ⟨k.1, hk⟩ else 0

/-- For any permutation `π` of `Fin K` and `R ≥ 0` supported on `C`, `a_π · (R, 0) ≤ a_{π|_C} · R`. -/
lemma permDot_pad4_le {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K)
    (hball : ∀ i : Fin 4, 0 < pRec (marginal4 hK P) {i})
    {R : Fin 4 → ℝ} (hR0 : ∀ i, 0 ≤ R i) (π : Equiv.Perm (Fin K)) :
    ∃ πC : Equiv.Perm (Fin 4),
      permDot P π (pad4 hK R) ≤ permDot (marginal4 hK P) πC R := by
  -- Order `Fin 4` by the position `π.symm (embed4 hK i) : Fin K`.
  let pos : Fin 4 ↪ Fin K := ⟨fun i => π.symm (embed4 hK i),
    fun a b h => embed4_injective hK (π.symm.injective h)⟩
  let S : Finset (Fin K) := Finset.univ.image pos
  have hcard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ pos.injective, Finset.card_fin]
  let ordEmb : Fin 4 ↪o Fin K := S.orderEmbOfFin hcard
  -- For each `j : Fin 4`, `ordEmb j ∈ S`, so `ordEmb j = pos i` for a unique `i : Fin 4`.
  have hmem : ∀ j : Fin 4, ∃ i : Fin 4, pos i = ordEmb j := fun j => by
    have hm : ordEmb j ∈ S := Finset.orderEmbOfFin_mem S hcard j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi⟩
  let f : Fin 4 → Fin 4 := fun j => Classical.choose (hmem j)
  have hf_spec : ∀ j : Fin 4, pos (f j) = ordEmb j := fun j => Classical.choose_spec (hmem j)
  have hf_inj : Function.Injective f := fun a b h => by
    apply ordEmb.injective
    rw [← hf_spec a, ← hf_spec b, h]
  let πC : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨πC, ?_⟩
  unfold permDot
  -- Only `j ∈ S` contribute nonzero terms to `permDot P π (pad4 hK R)`.
  have hsub : S ⊆ Finset.univ := Finset.subset_univ S
  rw [← Finset.sum_subset hsub]
  · -- Re-index `S` by `ordEmb : Fin 4 ↪o Fin K`.
    have hS_eq : S = Finset.univ.image ordEmb := by
      ext x; constructor
      · intro hx
        have hrange := Finset.range_orderEmbOfFin S hcard
        have : x ∈ Set.range ordEmb := by rwa [hrange]
        obtain ⟨j, rfl⟩ := this
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · intro hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.orderEmbOfFin_mem S hcard j
    rw [hS_eq, Finset.sum_image (fun a _ b _ h => ordEmb.injective h)]
    refine Finset.sum_le_sum fun j _ => ?_
    have hπj : π (ordEmb j) = embed4 hK (πC j) := by
      have h1 : pos (πC j) = ordEmb j := hf_spec j
      change π.symm (embed4 hK (πC j)) = ordEmb j at h1
      rw [← h1, Equiv.apply_symm_apply]
    have hnum : pad4 hK R (π (ordEmb j)) = R (πC j) := by
      rw [hπj]; simp [pad4, embed4]
    rw [hnum]
    have hpref_sub : ((Finset.Iic j).image πC).image (embed4 hK) ⊆
        (Finset.Iic (ordEmb j)).image π := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hi
      have hle : ordEmb j' ≤ ordEmb j := ordEmb.monotone (Finset.mem_Iic.mp hj')
      have hπj' : π (ordEmb j') = embed4 hK (πC j') := by
        have h1 : pos (πC j') = ordEmb j' := hf_spec j'
        change π.symm (embed4 hK (πC j')) = ordEmb j' at h1
        rw [← h1, Equiv.apply_symm_apply]
      rw [← hπj']
      exact Finset.mem_image_of_mem π (Finset.mem_Iic.mpr hle)
    have hp_le : pRec (marginal4 hK P) ((Finset.Iic j).image πC) ≤
        pRec P ((Finset.Iic (ordEmb j)).image π) := by
      rw [pRec_marginal4]
      exact pRec_mono P hpref_sub
    have hp_pos : 0 < pRec (marginal4 hK P) ((Finset.Iic j).image πC) := by
      have hmemj : {πC j} ⊆ (Finset.Iic j).image πC := by
        simp [Finset.singleton_subset_iff]
      exact lt_of_lt_of_le (hball (πC j)) (pRec_mono _ hmemj)
    exact div_le_div_of_nonneg_left (hR0 (πC j)) hp_pos hp_le
  · intro j _ hjS
    have hge4 : ¬ (π j).1 < 4 := by
      intro hlt
      apply hjS
      refine Finset.mem_image.mpr ⟨⟨(π j).1, hlt⟩, Finset.mem_univ _, ?_⟩
      change π.symm (embed4 hK ⟨(π j).1, hlt⟩) = j
      have hEq : embed4 hK ⟨(π j).1, hlt⟩ = π j := Fin.ext rfl
      rw [hEq, Equiv.symm_apply_apply]
    simp [pad4, hge4]

/-- **Corollary 1 (`cor:K5`)**: For every `K ≥ 4` and spatially independent erasures with
`0 < ε_1 < ε_2 ≤ ε_3 ≤ ε_4 < 1`, `peRelaxed P ⊂ outerBound P` strictly (and hence
`peInnerBound P extraFamily ⊂ outerBound P` for every family of ordering-dependent extra
constraints), with witness `Rbar ∈ outerBound P \ peRelaxed P`, and there is an open cone of
directions with positive deficiency containing strictly positive directions. -/
theorem corollary_K_ge_4 {K : ℕ} (hK : 4 ≤ K) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1)
    (h01 : ε (embed4 hK 0) < ε (embed4 hK 1))
    (h_out4 : rStar (fun i : Fin 4 => ε (embed4 hK i)) (fun i => h0 _) (fun i => h1 _) ∈
      outerBound (indepLaw (fun i : Fin 4 => ε (embed4 hK i)) (fun i => h0 _) (fun i => h1 _))) :
    let P := indepLaw ε h0 h1
    let Rbar := pad4 hK (rStar (fun i : Fin 4 => ε (embed4 hK i)) (fun i => h0 _) (fun i => h1 _))
    (peRelaxed P ⊂ outerBound P) ∧
    (∀ {ι : Type*} (extraFamily : ι → (Finset (Fin K) → ℝ) →
      (Fin K → Finset (Fin K) → Finset (Fin K) → ℝ) → Prop),
      peInnerBound P extraFamily ⊂ outerBound P) ∧
    (Rbar ∈ outerBound P ∧ Rbar ∉ peRelaxed P) ∧
    (∃ U : Set (Fin K → ℝ), IsOpen U ∧ Rbar ∈ U ∧
      (∃ R_pos ∈ U, ∀ k : Fin K, 0 < R_pos k) ∧
      ∀ c : ℝ, 0 < c → ∀ R ∈ U, (∀ k, 0 ≤ (c • R) k) →
        supScale (peRelaxed P) (c • R) < supScale (outerBound P) (c • R)) := by
  dsimp only
  let P := indepLaw ε h0 h1
  let ε4 : Fin 4 → ℝ := fun i => ε (embed4 hK i)
  let h04 : ∀ i, 0 < ε4 i := fun i => h0 _
  let h14 : ∀ i, ε4 i < 1 := fun i => h1 _
  let R4 := rStar ε4 h04 h14
  let Rbar := pad4 hK R4
  have hmarg : marginal4 hK P = indepLaw ε4 h04 h14 := marginal4_indepLaw hK ε h0 h1
  have hp2 : 0 < pRec P {embed4 hK 2} := pRec_indepLaw_pos ε h0 h1 (Finset.singleton_nonempty _)
  have hp3 : 0 < pRec P {embed4 hK 3} := pRec_indepLaw_pos ε h0 h1 (Finset.singleton_nonempty _)
  have hballK : ∀ k : Fin K, 0 < pRec P {k} := fun k => pRec_indepLaw_pos ε h0 h1 (by simp)
  have hball4 : ∀ i : Fin 4, 0 < pRec (marginal4 hK P) {i} := fun i => by
    rw [hmarg]; exact pRec_indepLaw_pos ε4 h04 h14 (by simp)
  have hRbar_out : Rbar ∈ outerBound P := by
    refine ⟨fun k => by
      unfold Rbar pad4; split_ifs
      · exact le_of_lt (rStar_pos ε4 h04 h14 _)
      · exact le_rfl, fun π => ?_⟩
    obtain ⟨πC, hle⟩ := permDot_pad4_le hK P hball4 (fun i => le_of_lt (rStar_pos ε4 h04 h14 i)) π
    rw [hmarg] at hle
    exact hle.trans (h_out4.2 πC)
  have hRbar_gap : 1 < ∑ k : Fin K, gammaLift hK P k * Rbar k := by
    have hsum : ∑ k : Fin K, gammaLift hK P k * Rbar k =
        ∑ i : Fin 4, gamma4 (indepLaw ε4 h04 h14) i * R4 i := by
      let C : Finset (Fin K) := Finset.univ.image (embed4 hK)
      rw [← Finset.sum_subset (Finset.subset_univ C)]
      · rw [Finset.sum_image (fun a _ b _ h => embed4_injective hK h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (embed4 hK i).1 < 4 := i.2
        have hfin : (⟨(embed4 hK i).1, hi⟩ : Fin 4) = i := Fin.ext rfl
        simp [gammaLift, Rbar, pad4, hi, hmarg, hfin]
      · intro k _ hkC
        have hge4 : ¬ k.1 < 4 := fun hlt =>
          hkC (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [Rbar, pad4, hge4]
    rw [hsum]
    have hid := gap_identity ε4 h04 h14
    have hg := gap_pos ε4 h04 h14 h01
    linarith
  have hRbar_not_rel : Rbar ∉ peRelaxed P := fun hmem => by
    have hle := theorem_dual_valid hK P hp2 hp3 hmem
    linarith
  have hrel_ssub : peRelaxed P ⊂ outerBound P :=
    ⟨peRelaxed_subset_outerBound P hballK, fun hsub => hRbar_not_rel (hsub hRbar_out)⟩
  obtain ⟨U, hU_open, hRbar_U, hU_prop⟩ :=
    open_cone_of_strict_gap hK P hp2 hp3 hballK hRbar_out hRbar_gap
  -- An open neighborhood of `Rbar` contains a strictly positive vector `Rbar + δ · 1`.
  have hex_pos : ∃ R_pos ∈ U, ∀ k : Fin K, 0 < R_pos k := by
    rw [Metric.isOpen_iff] at hU_open
    obtain ⟨δ, hδpos, hballU⟩ := hU_open Rbar hRbar_U
    let R_pos : Fin K → ℝ := fun k => Rbar k + δ / 2
    refine ⟨R_pos, hballU ?_, fun k => ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
      intro k
      rw [Real.dist_eq]
      have : R_pos k - Rbar k = δ / 2 := by dsimp [R_pos]; ring
      rw [this, abs_of_pos (by linarith)]
      linarith
    · have hnn : 0 ≤ Rbar k := hRbar_out.1 k
      dsimp [R_pos]; linarith
  exact ⟨hrel_ssub,
    fun extraFamily =>
      ⟨(peInnerBound_subset_peRelaxed P extraFamily).trans hrel_ssub.1,
        fun hsub => hRbar_not_rel ((peInnerBound_subset_peRelaxed P extraFamily) (hsub hRbar_out))⟩,
    ⟨hRbar_out, hRbar_not_rel⟩, ⟨U, hU_open, hRbar_U, hex_pos, hU_prop⟩⟩

/-! ### Receiver Relabeling for Unsorted Channels in Corollary 1 -/

private def finsetImageEquiv {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    Finset (Fin K) ≃ Finset (Fin K) where
  toFun := fun S => S.image σ
  invFun := fun S => S.image σ.symm
  left_inv := fun S => by
    ext x; simp [Finset.mem_image]
  right_inv := fun S => by
    ext x; simp [Finset.mem_image]

private lemma image_compl_eq {K : ℕ} (σ : Equiv.Perm (Fin K)) (S : Finset (Fin K)) :
    Finset.univ \ S.image σ = (Finset.univ \ S).image σ := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩
    intro hmem
    exact hx ⟨σ.symm x, hmem, σ.apply_symm_apply x⟩
  · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
    exact ha ((σ.injective hEq) ▸ hb)

private lemma indepLaw_pmf_image {K : ℕ} (σ : Equiv.Perm (Fin K)) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (E : Finset (Fin K)) :
    (indepLaw ε h0 h1).pmf (E.image σ) =
      (indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i))).pmf E := by
  simp only [indepLaw, image_compl_eq, Function.comp_apply]
  rw [Finset.prod_image (fun a _ b _ h => σ.injective h),
      Finset.prod_image (fun a _ b _ h => σ.injective h)]

private lemma pRec_indepLaw_image {K : ℕ} (σ : Equiv.Perm (Fin K)) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (S : Finset (Fin K)) :
    pRec (indepLaw ε h0 h1) (S.image σ) =
      pRec (indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i))) S := by
  rw [pRec_indepLaw, pRec_indepLaw, Finset.prod_image (fun a _ b _ h => σ.injective h)]
  rfl

private lemma fRec_indepLaw_image {K : ℕ} (σ : Equiv.Perm (Fin K)) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (S B : Finset (Fin K)) :
    fRec (indepLaw ε h0 h1) (S.image σ) (B.image σ) =
      fRec (indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i))) S B := by
  unfold fRec
  refine (Fintype.sum_equiv (finsetImageEquiv σ) _ _ fun E => ?_).symm
  dsimp only [finsetImageEquiv, Equiv.coe_fn_mk]
  rw [indepLaw_pmf_image]
  have hiff : (S ⊆ E ∧ Disjoint E B) ↔ (S.image σ ⊆ E.image σ ∧ Disjoint (E.image σ) (B.image σ)) := by
    constructor
    · rintro ⟨h1', h2'⟩
      refine ⟨Finset.image_subset_image h1', Finset.disjoint_left.mpr fun x hxE hxB => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxE
      obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hxB
      exact Finset.disjoint_left.mp h2' ha ((σ.injective hEq) ▸ hb)
    · rintro ⟨h1', h2'⟩
      refine ⟨fun a ha => ?_, Finset.disjoint_left.mpr fun a haE haB =>
        Finset.disjoint_left.mp h2' (Finset.mem_image_of_mem σ haE) (Finset.mem_image_of_mem σ haB)⟩
      obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp (h1' (Finset.mem_image_of_mem σ ha))
      exact (σ.injective hEq) ▸ hb
  exact if_congr hiff rfl rfl

private lemma permDot_indepLaw_comp {K : ℕ} (σ : Equiv.Perm (Fin K)) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (π : Equiv.Perm (Fin K)) (R : Fin K → ℝ) :
    permDot (indepLaw ε h0 h1) (π.trans σ) R =
      permDot (indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i))) π (R ∘ σ) := by
  unfold permDot
  refine Finset.sum_congr rfl fun j _ => ?_
  have himg : (Finset.Iic j).image (π.trans σ) = ((Finset.Iic j).image π).image σ := by
    ext x; simp [Finset.mem_image]
  rw [himg, pRec_indepLaw_image]
  rfl

private lemma mem_outerBound_indepLaw_comp {K : ℕ} (σ : Equiv.Perm (Fin K)) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (R : Fin K → ℝ) :
    R ∈ outerBound (indepLaw ε h0 h1) ↔
      (R ∘ σ) ∈ outerBound (indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i))) := by
  constructor
  · rintro ⟨hR0, hperm⟩
    refine ⟨fun k => hR0 (σ k), fun π => ?_⟩
    rw [← permDot_indepLaw_comp]
    exact hperm (π.trans σ)
  · rintro ⟨hR0, hperm⟩
    refine ⟨fun k => by simpa using hR0 (σ.symm k), fun π => ?_⟩
    have h1' := hperm (π.trans σ.symm)
    rw [← permDot_indepLaw_comp] at h1'
    have hπ : (π.trans σ.symm).trans σ = π := by ext i; simp
    rwa [hπ] at h1'

private lemma mem_peRelaxed_indepLaw_comp_of_mem {K : ℕ} (σ : Equiv.Perm (Fin K)) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) {R : Fin K → ℝ}
    (hR : R ∈ peRelaxed (indepLaw ε h0 h1)) :
    (R ∘ σ) ∈ peRelaxed (indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i))) := by
  rcases hR with ⟨hR0, x, w, hx0, hw0, hw_out, hP1, hP2, hP3, hP4⟩
  let x' : Finset (Fin K) → ℝ := fun T => x (T.image σ)
  let w' : Fin K → Finset (Fin K) → Finset (Fin K) → ℝ :=
    fun k S T => w (σ k) (S.image σ) (T.image σ)
  have hsub_iff : ∀ S T : Finset (Fin K), T.image σ ⊆ S.image σ ↔ T ⊆ S := by
    intro S T; constructor
    · intro h a ha
      obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem σ ha))
      exact (σ.injective hEq) ▸ hb
    · exact Finset.image_subset_image
  have hmem_iff : ∀ (k : Fin K) (S : Finset (Fin K)), σ k ∈ S.image σ ↔ k ∈ S := by
    intro k S; simp [Finset.mem_image]
  refine ⟨fun k => hR0 (σ k), x', w', fun T => hx0 _, fun k S T => hw0 _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro k S T hnot
    apply hw_out
    rwa [hsub_iff, hmem_iff]
  · calc ∑ T : Finset (Fin K), x' T
        = ∑ T : Finset (Fin K), x T :=
          Fintype.sum_equiv (finsetImageEquiv σ) _ _ fun _ => rfl
      _ ≤ 1 := hP1
  · intro T hT k hk
    have hT' : (T.image σ).Nonempty := hT.image σ
    have hk' : σ k ∈ T.image σ := Finset.mem_image_of_mem σ hk
    have herase : (T.image σ).erase (σ k) = (T.erase k).image σ := by
      ext y; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩
        exact ⟨a, ⟨fun h => hne (by rw [h]), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
        exact ⟨fun h => hne (σ.injective h), a, ha, rfl⟩
    have hsum_eq :
        ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S), w' k S (T.erase k) =
        ∑ S' ∈ Finset.univ.filter (fun S' => (T.image σ).erase (σ k) ⊆ S' ∧ σ k ∉ S'),
          w (σ k) S' ((T.image σ).erase (σ k)) := by
      refine Finset.sum_bij (fun S _ => S.image σ) ?_ ?_ ?_ ?_
      · intro S hS
        have ⟨h1', h2'⟩ := (Finset.mem_filter.mp hS).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, herase, hsub_iff, hmem_iff]
        exact ⟨h1', h2'⟩
      · intro S₁ _ S₂ _ hEq
        exact (finsetImageEquiv σ).injective hEq
      · intro S' hS'
        have ⟨h1', h2'⟩ := (Finset.mem_filter.mp hS').2
        refine ⟨S'.image σ.symm, ?_, (finsetImageEquiv σ).apply_symm_apply S'⟩
        have hEqS' : (S'.image σ.symm).image σ = S' := (finsetImageEquiv σ).apply_symm_apply S'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hsub_iff _ _, ← hmem_iff _ _, hEqS', ← herase]
        exact ⟨h1', h2'⟩
      · intro S _
        simp only [w', herase]
    rw [hsum_eq]
    exact hP2 (T.image σ) hT' (σ k) hk'
  · intro k
    have huniv : (Finset.univ : Finset (Fin K)).image σ = Finset.univ := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ.symm y, σ.apply_symm_apply y⟩
    have h1' := hP3 (σ k)
    rw [← huniv, pRec_indepLaw_image] at h1'
    simpa [w', Function.comp_apply] using h1'
  · intro k S hS hkS
    have hS' : (S.image σ).Nonempty := hS.image σ
    have hkS' : σ k ∉ S.image σ := by rwa [hmem_iff]
    have hP4' := hP4 (σ k) (S.image σ) hS' hkS'
    have hL :
        ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬S ⊆ S1),
          ∑ T1 ∈ (S1 ∩ S).powerset,
            fRec (indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i)))
              (S \ T1) (Finset.univ \ S) * w' k S1 T1 =
        ∑ S1' ∈ Finset.univ.filter (fun S1' => σ k ∉ S1' ∧ ¬S.image σ ⊆ S1'),
          ∑ T1' ∈ (S1' ∩ S.image σ).powerset,
            fRec (indepLaw ε h0 h1) (S.image σ \ T1') (Finset.univ \ S.image σ) *
              w (σ k) S1' T1' := by
      refine Finset.sum_bij (fun S1 _ => S1.image σ) ?_ ?_ ?_ ?_
      · intro S1 hS1
        have ⟨h1', h2'⟩ := (Finset.mem_filter.mp hS1).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff, hsub_iff]
        exact ⟨h1', h2'⟩
      · intro S₁ _ S₂ _ hEq; exact (finsetImageEquiv σ).injective hEq
      · intro S1' hS1'
        have ⟨h1', h2'⟩ := (Finset.mem_filter.mp hS1').2
        refine ⟨S1'.image σ.symm, ?_, (finsetImageEquiv σ).apply_symm_apply S1'⟩
        have hEqS1 : (S1'.image σ.symm).image σ = S1' := (finsetImageEquiv σ).apply_symm_apply S1'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hmem_iff _ _, ← hsub_iff _ _, hEqS1]
        exact ⟨h1', h2'⟩
      · intro S1 _
        have hinter : S1.image σ ∩ S.image σ = (S1 ∩ S).image σ := by
          ext y; simp only [Finset.mem_inter, Finset.mem_image]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hEq⟩⟩
            exact ⟨a, ⟨ha, (σ.injective hEq) ▸ hb⟩, rfl⟩
          · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
            exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
        rw [hinter]
        refine Finset.sum_bij (fun T1 _ => T1.image σ) ?_ ?_ ?_ ?_
        · intro T1 hT1
          exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hT1))
        · intro T₁ _ T₂ _ hEq; exact (finsetImageEquiv σ).injective hEq
        · intro T1' hT1'
          refine ⟨T1'.image σ.symm, ?_, (finsetImageEquiv σ).apply_symm_apply T1'⟩
          have hEqT1 : (T1'.image σ.symm).image σ = T1' := (finsetImageEquiv σ).apply_symm_apply T1'
          rw [Finset.mem_powerset, ← hsub_iff, hEqT1]
          exact Finset.mem_powerset.mp hT1'
        · intro T1 _
          have hsdiff : S.image σ \ T1.image σ = (S \ T1).image σ := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
              exact ⟨a, ⟨ha, fun h => hnot ⟨a, h, rfl⟩⟩, rfl⟩
            · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
              exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hEq⟩ => hnot ((σ.injective hEq) ▸ hb)⟩
          rw [hsdiff, image_compl_eq, fRec_indepLaw_image]
    have hR' :
        pRec (indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i))) (Finset.univ \ S) *
          ∑ T1 ∈ S.powerset, w' k S T1 =
        pRec (indepLaw ε h0 h1) (Finset.univ \ S.image σ) *
          ∑ T1' ∈ (S.image σ).powerset, w (σ k) (S.image σ) T1' := by
      rw [image_compl_eq, pRec_indepLaw_image]
      congr 1
      refine Finset.sum_bij (fun T1 _ => T1.image σ) ?_ ?_ ?_ ?_
      · intro T1 hT1
        exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hT1))
      · intro T₁ _ T₂ _ hEq; exact (finsetImageEquiv σ).injective hEq
      · intro T1' hT1'
        refine ⟨T1'.image σ.symm, ?_, (finsetImageEquiv σ).apply_symm_apply T1'⟩
        have hEqT1 : (T1'.image σ.symm).image σ = T1' := (finsetImageEquiv σ).apply_symm_apply T1'
        rw [Finset.mem_powerset, ← hsub_iff, hEqT1]
        exact Finset.mem_powerset.mp hT1'
      · intro T1 _; rfl
    rw [hL, hR']
    exact hP4'

private lemma mem_peRelaxed_indepLaw_comp {K : ℕ} (σ : Equiv.Perm (Fin K)) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) (R : Fin K → ℝ) :
    R ∈ peRelaxed (indepLaw ε h0 h1) ↔
      (R ∘ σ) ∈ peRelaxed (indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i))) := by
  constructor
  · exact mem_peRelaxed_indepLaw_comp_of_mem σ ε h0 h1
  · intro h
    have hback := mem_peRelaxed_indepLaw_comp_of_mem σ.symm (ε ∘ σ)
      (fun i => h0 (σ i)) (fun i => h1 (σ i)) h
    have hε : (ε ∘ σ) ∘ σ.symm = ε := by ext i; simp
    have hR : (R ∘ σ) ∘ σ.symm = R := by ext i; simp
    have hlaw : indepLaw ((ε ∘ σ) ∘ σ.symm)
        (fun i => h0 (σ (σ.symm i))) (fun i => h1 (σ (σ.symm i))) = indepLaw ε h0 h1 := by
      cases hA : indepLaw ((ε ∘ σ) ∘ σ.symm)
          (fun i => h0 (σ (σ.symm i))) (fun i => h1 (σ (σ.symm i))) with
      | mk p1 _ _ =>
        cases hB : indepLaw ε h0 h1 with
        | mk p2 _ _ =>
          congr 1; funext S
          have : (indepLaw ((ε ∘ σ) ∘ σ.symm)
              (fun i => h0 (σ (σ.symm i))) (fun i => h1 (σ (σ.symm i)))).pmf S =
              (indepLaw ε h0 h1).pmf S := by simp [indepLaw]
          rw [hA, hB] at this; exact this
    rwa [hR, hlaw] at hback

/-- **Corollary 1 (`cor:K5`, unsorted channels)**: For every `K ≥ 4` and spatially independent
erasures `ε ∈ (0, 1)^K` with a unique strictly strongest receiver `ε_{(1)} < ε_{(2)}`
(i.e. `∃ i₀, ∀ j ≠ i₀, ε i₀ < ε j`), `peRelaxed P ⊂ outerBound P` strictly (and hence
`peInnerBound P extraFamily ⊂ outerBound P` for every family of ordering-dependent extra
constraints), and there is an open cone of directions with positive deficiency containing
strictly positive directions. Takes the certified 20-inequality part of Lemma 3 as an explicit
hypothesis `h_lemma3`. -/
theorem corollary_K_ge_4_unsorted {K : ℕ} (hK : 4 ≤ K) (ε : Fin K → ℝ)
    (h0 : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1)
    (hmin : ∃ i₀ : Fin K, ∀ j : Fin K, j ≠ i₀ → ε i₀ < ε j)
    (h_lemma3 : ∀ (δ : Fin 4 → ℝ) (hd0 : ∀ i, 0 < δ i) (hd1 : ∀ i, δ i < 1),
      δ 0 < δ 1 → δ 1 ≤ δ 2 → δ 2 ≤ δ 3 →
      rStar δ hd0 hd1 ∈ outerBound (indepLaw δ hd0 hd1)) :
    let P := indepLaw ε h0 h1
    (peRelaxed P ⊂ outerBound P) ∧
    (∀ {ι : Type*} (extraFamily : ι → (Finset (Fin K) → ℝ) →
      (Fin K → Finset (Fin K) → Finset (Fin K) → ℝ) → Prop),
      peInnerBound P extraFamily ⊂ outerBound P) ∧
    (∃ U : Set (Fin K → ℝ), IsOpen U ∧
      (∃ R_pos ∈ U, ∀ k : Fin K, 0 < R_pos k) ∧
      ∀ c : ℝ, 0 < c → ∀ R ∈ U, (∀ k, 0 ≤ (c • R) k) →
        supScale (peRelaxed P) (c • R) < supScale (outerBound P) (c • R)) := by
  dsimp only
  let P := indepLaw ε h0 h1
  -- Sort `ε` via `σ : Equiv.Perm (Fin K)` with `Monotone (ε ∘ σ)`.
  let σ : Equiv.Perm (Fin K) := Tuple.sort ε
  have hmono : Monotone (ε ∘ σ) := Tuple.monotone_sort ε
  have h01 : (ε ∘ σ) (embed4 hK 0) < (ε ∘ σ) (embed4 hK 1) := by
    obtain ⟨i₀, hi₀⟩ := hmin
    have hne : σ (embed4 hK 1) ≠ σ (embed4 hK 0) := fun h => by
      have h10 := congrArg Fin.val (σ.injective h)
      simp [embed4] at h10
    have hle : ε (σ (embed4 hK 0)) ≤ ε i₀ := by
      have h0le : embed4 hK 0 ≤ σ.symm i₀ := Nat.zero_le _
      have := hmono h0le
      simpa [Function.comp_apply] using this
    have h0eq : σ (embed4 hK 0) = i₀ := by
      by_contra hne0
      exact not_lt_of_ge hle (hi₀ _ hne0)
    have h1ne : σ (embed4 hK 1) ≠ i₀ := h0eq ▸ hne
    simpa [Function.comp_apply, h0eq] using hi₀ _ h1ne
  have h12 : (ε ∘ σ) (embed4 hK 1) ≤ (ε ∘ σ) (embed4 hK 2) :=
    hmono (show (embed4 hK 1 : Fin K) ≤ embed4 hK 2 by simp [embed4, Fin.le_def])
  have h23 : (ε ∘ σ) (embed4 hK 2) ≤ (ε ∘ σ) (embed4 hK 3) :=
    hmono (show (embed4 hK 2 : Fin K) ≤ embed4 hK 3 by simp [embed4, Fin.le_def])
  have h_out4 := h_lemma3 (fun i : Fin 4 => (ε ∘ σ) (embed4 hK i))
    (fun i => h0 _) (fun i => h1 _) h01 h12 h23
  obtain ⟨_, _, ⟨hRbar_out, hRbar_not_rel⟩, ⟨U', hU'_open, _, ⟨R_pos', hRpos'_in, hRpos'_pos⟩, hU'_prop⟩⟩ :=
    corollary_K_ge_4.{0} hK (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i)) h01 h_out4
  let P' := indepLaw (ε ∘ σ) (fun i => h0 (σ i)) (fun i => h1 (σ i))
  have hballK : ∀ k : Fin K, 0 < pRec P {k} := fun k => pRec_indepLaw_pos ε h0 h1 (by simp)
  let Rbar0 : Fin K → ℝ :=
    pad4 hK (rStar (fun i : Fin 4 => (ε ∘ σ) (embed4 hK i)) (fun i => h0 _) (fun i => h1 _))
  let Rbar : Fin K → ℝ := Rbar0 ∘ σ.symm
  have hRbar_comp : Rbar ∘ σ = Rbar0 := by ext k; simp [Rbar]
  have hRbar_out_P : Rbar ∈ outerBound P :=
    (mem_outerBound_indepLaw_comp σ ε h0 h1 Rbar).mpr (hRbar_comp.symm ▸ hRbar_out)
  have hRbar_not_rel_P : Rbar ∉ peRelaxed P := fun hmem => by
    have h1' := (mem_peRelaxed_indepLaw_comp σ ε h0 h1 Rbar).mp hmem
    rw [hRbar_comp] at h1'
    exact hRbar_not_rel h1'
  have hrel_ssub : peRelaxed P ⊂ outerBound P :=
    ⟨peRelaxed_subset_outerBound P hballK, fun hsub => hRbar_not_rel_P (hsub hRbar_out_P)⟩
  let U : Set (Fin K → ℝ) := (fun R : Fin K → ℝ => R ∘ σ) ⁻¹' U'
  have hcont : Continuous (fun R : Fin K → ℝ => R ∘ σ) :=
    continuous_pi fun k => continuous_apply (σ k)
  have hU_open : IsOpen U := hU'_open.preimage hcont
  refine ⟨hrel_ssub,
    fun extraFamily =>
      ⟨(peInnerBound_subset_peRelaxed P extraFamily).trans hrel_ssub.1,
        fun hsub => hRbar_not_rel_P ((peInnerBound_subset_peRelaxed P extraFamily) (hsub hRbar_out_P))⟩,
    U, hU_open, ⟨R_pos' ∘ σ.symm, ?_, fun k => hRpos'_pos (σ.symm k)⟩, ?_⟩
  · change (R_pos' ∘ σ.symm) ∘ σ ∈ U'
    have : (R_pos' ∘ σ.symm) ∘ σ = R_pos' := by ext k; simp
    rwa [this]
  · intro c hc R hR hnn
    have hR' : R ∘ σ ∈ U' := hR
    have hnn' : ∀ k, 0 ≤ (c • (R ∘ σ)) k := fun k => by
      simpa [Pi.smul_apply] using hnn (σ k)
    have hrel_eq : supScale (peRelaxed P) (c • R) = supScale (peRelaxed P') (c • (R ∘ σ)) := by
      unfold supScale; congr 1; ext t
      simp only [Set.mem_setOf_eq]
      rw [mem_peRelaxed_indepLaw_comp σ ε h0 h1]
      rfl
    have hout_eq : supScale (outerBound P) (c • R) = supScale (outerBound P') (c • (R ∘ σ)) := by
      unfold supScale; congr 1; ext t
      simp only [Set.mem_setOf_eq]
      rw [mem_outerBound_indepLaw_comp σ ε h0 h1]
      rfl
    rw [hrel_eq, hout_eq]
    exact hU'_prop c hc (R ∘ σ) hR' hnn'

end Theorem2AndCorollary1

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
