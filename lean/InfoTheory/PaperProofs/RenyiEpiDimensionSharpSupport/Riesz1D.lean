import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.RieszRearrangement

/-!
# 1D Riesz Rearrangement for Measurable Sets and Bounded Compactly Supported Functions

Lifts `riesz_1d_interval_lists` from `RieszRearrangement.lean` to:
1. `riesz_1d_sets`: arbitrary finite-measure measurable sets `A, B, C ⊆ ℝ`.
2. `symmRearr1D`: symmetric decreasing rearrangement `f^*` of a bounded compactly supported
   nonnegative measurable function `f : ℝ → ℝ`.
3. `riesz_1d_bdd_supp`: `∫ u, ∫ v, f u * g v * h (u - v) ≤ ∫ u, ∫ v, f^* u * g^* v * h^* (u - v)`.
4. Properties of `symmRearr1D`: preserves `L¹` and `L^α` norms, preserves support in `[-R, R]`,
   1-Lipschitz under vertical shifts (`f ≤ g + c ⇒ f^* ≤ g^* + c`), and strictly increases
   `∫ f(t) exp(-t²) dt` unless `f = f^*` (for continuous `f`).
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

/-! ## Part 1: Merging Overlapping Intervals into a Sorted Disjoint List -/

/-- Insert a `CInterval` into a list sorted by left endpoint `I.center - I.half`. -/
noncomputable def insertByLeft (I : CInterval) : List CInterval → List CInterval
  | [] => [I]
  | J :: rest =>
    if I.center - I.half ≤ J.center - J.half then I :: J :: rest
    else J :: insertByLeft I rest

/-- Sort a list of `CInterval`s by left endpoint `I.center - I.half`. -/
noncomputable def sortByLeft : List CInterval → List CInterval
  | [] => []
  | I :: rest => insertByLeft I (sortByLeft rest)

/-- Merge overlapping/touching intervals in a list sorted by left endpoint. -/
noncomputable def mergeLeftSortedAux (cur : CInterval) : List CInterval → List CInterval
  | [] => [cur]
  | J :: rest =>
    if J.center - J.half ≤ cur.center + cur.half then
      let lo := cur.center - cur.half
      let hi := max (cur.center + cur.half) (J.center + J.half)
      let merged : CInterval := {
        center := (lo + hi) / 2
        half := (hi - lo) / 2
        half_nonneg := by
          have : lo ≤ hi := le_trans (by linarith [cur.half_nonneg]) (le_max_left _ _)
          linarith
      }
      mergeLeftSortedAux merged rest
    else
      cur :: mergeLeftSortedAux J rest

noncomputable def mergeOverlapping (L : List CInterval) : List CInterval :=
  match sortByLeft L with
  | [] => []
  | I :: rest => mergeLeftSortedAux I rest

/-- Union of all closed intervals in a list `L`. -/
def intervalListUnion (L : List CInterval) : Set ℝ :=
  ⋃ I ∈ L, Icc (I.center - I.half) (I.center + I.half)

lemma measurableSet_intervalListUnion (L : List CInterval) : MeasurableSet (intervalListUnion L) := by
  induction L with
  | nil => simp [intervalListUnion]
  | cons I rest ih =>
    have : intervalListUnion (I :: rest) = Icc (I.center - I.half) (I.center + I.half) ∪ intervalListUnion rest := by
      ext x; simp [intervalListUnion]
    rw [this]; exact measurableSet_Icc.union ih

lemma intervalListUnion_insertByLeft (I : CInterval) (L : List CInterval) :
    intervalListUnion (insertByLeft I L) = Icc (I.center - I.half) (I.center + I.half) ∪ intervalListUnion L := by
  induction L with
  | nil => ext x; simp [insertByLeft, intervalListUnion]
  | cons J rest ih =>
    simp only [insertByLeft]
    split_ifs
    · ext x; simp [intervalListUnion]
    · ext x
      have h1 := Set.ext_iff.mp ih x
      simp only [intervalListUnion, List.mem_cons, mem_iUnion, mem_union, exists_prop] at h1 ⊢
      constructor
      · rintro ⟨K, rfl | hK, hxK⟩
        · exact Or.inr ⟨K, Or.inl rfl, hxK⟩
        · rcases h1.mp ⟨K, hK, hxK⟩ with hI | ⟨K', hK', hxK'⟩
          · exact Or.inl hI
          · exact Or.inr ⟨K', Or.inr hK', hxK'⟩
      · rintro (hI | ⟨K, rfl | hK, hxK⟩)
        · obtain ⟨K', hK', hxK'⟩ := h1.mpr (Or.inl hI)
          exact ⟨K', Or.inr hK', hxK'⟩
        · exact ⟨K, Or.inl rfl, hxK⟩
        · obtain ⟨K', hK', hxK'⟩ := h1.mpr (Or.inr ⟨K, hK, hxK⟩)
          exact ⟨K', Or.inr hK', hxK'⟩

lemma intervalListUnion_sortByLeft (L : List CInterval) :
    intervalListUnion (sortByLeft L) = intervalListUnion L := by
  induction L with
  | nil => rfl
  | cons I rest ih =>
    rw [sortByLeft, intervalListUnion_insertByLeft, ih]
    ext x; simp [intervalListUnion]

/-- Helper predicate: all elements of `L` have left endpoint `≥ lo`. -/
def AllLeftGe (lo : ℝ) : List CInterval → Prop
  | [] => True
  | I :: rest => lo ≤ I.center - I.half ∧ AllLeftGe lo rest

/-- Helper predicate: list is sorted by left endpoint. -/
def IsLeftSorted : List CInterval → Prop
  | [] => True
  | I :: rest => AllLeftGe (I.center - I.half) rest ∧ IsLeftSorted rest

lemma allLeftGe_mono {lo₁ lo₂ : ℝ} (h : lo₁ ≤ lo₂) {L : List CInterval} (hL : AllLeftGe lo₂ L) :
    AllLeftGe lo₁ L := by
  induction L with
  | nil => trivial
  | cons I rest ih => exact ⟨le_trans h hL.1, ih hL.2⟩

lemma allLeftGe_insertByLeft {lo : ℝ} {I : CInterval} {L : List CInterval}
    (hI : lo ≤ I.center - I.half) (hL : AllLeftGe lo L) :
    AllLeftGe lo (insertByLeft I L) := by
  induction L with
  | nil => exact ⟨hI, trivial⟩
  | cons J rest ih =>
    simp only [insertByLeft]
    split_ifs
    · exact ⟨hI, hL⟩
    · exact ⟨hL.1, ih hL.2⟩

lemma isLeftSorted_insertByLeft (I : CInterval) (L : List CInterval) (hL : IsLeftSorted L) :
    IsLeftSorted (insertByLeft I L) := by
  induction L with
  | nil => exact ⟨trivial, trivial⟩
  | cons J rest ih =>
    simp only [insertByLeft]
    split_ifs with h
    · exact ⟨⟨h, allLeftGe_mono h hL.1⟩, hL⟩
    · push Not at h
      exact ⟨allLeftGe_insertByLeft h.le hL.1, ih hL.2⟩

lemma isLeftSorted_sortByLeft (L : List CInterval) : IsLeftSorted (sortByLeft L) := by
  induction L with
  | nil => trivial
  | cons I rest ih => exact isLeftSorted_insertByLeft I (sortByLeft rest) ih

lemma mergeLeftSortedAux_props (cur : CInterval) (L : List CInterval)
    (hge : AllLeftGe (cur.center - cur.half) L) (hsort : IsLeftSorted L) :
    IsSortedIntervals (mergeLeftSortedAux cur L) ∧
    intervalListUnion (mergeLeftSortedAux cur L) =
      Icc (cur.center - cur.half) (cur.center + cur.half) ∪ intervalListUnion L ∧
    (match mergeLeftSortedAux cur L with
      | [] => False
      | H :: _ => H.center - H.half = cur.center - cur.half) := by
  induction L generalizing cur with
  | nil =>
    refine ⟨trivial, ?_, rfl⟩
    ext x; simp [mergeLeftSortedAux, intervalListUnion]
  | cons J rest ih =>
    simp only [mergeLeftSortedAux]
    split_ifs with hov
    · let lo := cur.center - cur.half
      let hi := max (cur.center + cur.half) (J.center + J.half)
      let merged : CInterval := {
        center := (lo + hi) / 2
        half := (hi - lo) / 2
        half_nonneg := by
          have : lo ≤ hi := le_trans (by linarith [cur.half_nonneg]) (le_max_left _ _)
          linarith
      }
      have hmlo : merged.center - merged.half = cur.center - cur.half := by
        dsimp only [merged, lo, hi]; ring
      have hmhi : merged.center + merged.half = max (cur.center + cur.half) (J.center + J.half) := by
        dsimp only [merged, lo, hi]; ring
      have hge' : AllLeftGe (merged.center - merged.half) rest := by
        rw [hmlo]; exact allLeftGe_mono hge.1 hsort.1
      obtain ⟨h1, h2, h3⟩ := ih merged hge' hsort.2
      refine ⟨h1, ?_, ?_⟩
      · rw [h2]
        ext x
        simp only [intervalListUnion, List.mem_cons, iUnion_iUnion_eq_or_left, mem_union, mem_Icc, hmlo, hmhi]
        constructor
        · rintro (⟨hlo_x, hhi_x⟩ | hrest)
          · rcases le_total (cur.center + cur.half) (J.center + J.half) with hmax | hmax
            · rw [max_eq_right hmax] at hhi_x
              rcases le_or_gt x (cur.center + cur.half) with hle | hgt
              · left; exact ⟨hlo_x, hle⟩
              · right; left; exact ⟨by linarith, hhi_x⟩
            · rw [max_eq_left hmax] at hhi_x
              left; exact ⟨hlo_x, hhi_x⟩
          · right; right; exact hrest
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | hrest)
          · left; exact ⟨h1, le_trans h2 (le_max_left _ _)⟩
          · left; exact ⟨le_trans hge.1 h1, le_trans h2 (le_max_right _ _)⟩
          · right; exact hrest
      · cases hm : mergeLeftSortedAux merged rest with
        | nil => rw [hm] at h3; exact h3
        | cons H tail => rw [hm] at h3; exact h3.trans hmlo
    · push Not at hov
      obtain ⟨h1, h2, h3⟩ := ih J hsort.1 hsort.2
      refine ⟨?_, ?_, rfl⟩
      · cases hm : mergeLeftSortedAux J rest with
        | nil => rw [hm] at h3; exact absurd h3 id
        | cons H tail =>
          rw [hm] at h1 h3
          exact ⟨by linarith, h1⟩
      · ext x
        have h2x := Set.ext_iff.mp h2 x
        simp only [intervalListUnion, List.mem_cons, mem_iUnion, mem_union, exists_prop] at h2x ⊢
        constructor
        · rintro ⟨K, rfl | hK, hxK⟩
          · exact Or.inl hxK
          · rcases h2x.mp ⟨K, hK, hxK⟩ with hJ | ⟨K', hK', hxK'⟩
            · exact Or.inr ⟨J, Or.inl rfl, hJ⟩
            · exact Or.inr ⟨K', Or.inr hK', hxK'⟩
        · rintro (hcur | ⟨K, rfl | hK, hxK⟩)
          · exact ⟨cur, Or.inl rfl, hcur⟩
          · obtain ⟨K', hK', hxK'⟩ := h2x.mpr (Or.inl hxK)
            exact ⟨K', Or.inr hK', hxK'⟩
          · obtain ⟨K', hK', hxK'⟩ := h2x.mpr (Or.inr ⟨K, hK, hxK⟩)
            exact ⟨K', Or.inr hK', hxK'⟩

lemma mergeOverlapping_props (L : List CInterval) :
    IsSortedIntervals (mergeOverlapping L) ∧
    intervalListUnion (mergeOverlapping L) = intervalListUnion L := by
  unfold mergeOverlapping
  have hsort := isLeftSorted_sortByLeft L
  have hunion := intervalListUnion_sortByLeft L
  cases hs : sortByLeft L with
  | nil =>
    rw [hs] at hunion
    exact ⟨trivial, hunion⟩
  | cons I rest =>
    rw [hs] at hsort hunion
    obtain ⟨h1, h2, _⟩ := mergeLeftSortedAux_props I rest hsort.1 hsort.2
    refine ⟨h1, ?_⟩
    rw [h2, ← hunion]
    ext x; simp [intervalListUnion]

/-- For a sorted list of non-overlapping intervals `L`, `volume (intervalListUnion L) = ENNReal.ofReal (2 * totalHalf L)`
and `∑_{I ∈ L} 1_I =ᵐ 1_{intervalListUnion L}`! -/
lemma sorted_list_sum_indicator_ae (L : List CInterval) (hL : IsSortedIntervals L) :
    (fun x : ℝ => (L.map fun I => (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) x).sum) =ᵐ[volume]
    (intervalListUnion L).indicator (fun _ => (1 : ℝ)) := by
  induction L with
  | nil =>
    refine Eventually.of_forall fun x => ?_
    simp [intervalListUnion]
  | cons I rest ih =>
    have hrest_sort : IsSortedIntervals rest := by
      cases rest with | nil => trivial | cons _ _ => exact hL.2
    have hih := ih hrest_sort
    have hpt_null : ∀ᵐ x : ℝ ∂volume, x ≠ I.center + I.half := by rw [ae_iff]; simp
    filter_upwards [hih, hpt_null] with x hx hne
    simp only [List.map_cons, List.sum_cons]
    rw [hx]
    have hrest_ge : ∀ y ∈ intervalListUnion rest, I.center + I.half ≤ y := by
      have hall : ∀ (M : List CInterval) (r : ℝ), IsSortedIntervals M →
          (match M with | [] => True | H :: _ => r ≤ H.center - H.half) →
          ∀ y ∈ intervalListUnion M, r ≤ y := by
        intro M
        induction M with
        | nil => intro r _ _ y hy; simp [intervalListUnion] at hy
        | cons H tail ihM =>
          intro r hM hr y hy
          simp only [intervalListUnion, List.mem_cons, iUnion_iUnion_eq_or_left, mem_union, mem_Icc] at hy
          rcases hy with ⟨h1, _⟩ | htail
          · exact le_trans hr h1
          · cases tail with
            | nil => simp [intervalListUnion] at htail
            | cons H2 tail2 =>
              exact ihM (H.center + H.half) hM.2 hM.1 y htail |>.trans' (by linarith [H.half_nonneg])
      exact hall rest (I.center + I.half) hrest_sort (by cases rest with | nil => trivial | cons J _ => exact hL.1)
    have hunion_eq : intervalListUnion (I :: rest) = Icc (I.center - I.half) (I.center + I.half) ∪ intervalListUnion rest := by
      ext z; simp [intervalListUnion]
    rw [hunion_eq]
    by_cases h1 : x ∈ Icc (I.center - I.half) (I.center + I.half)
    · have h2 : x ∉ intervalListUnion rest := fun h2 => hne (le_antisymm h1.2 (hrest_ge x h2))
      simp [h1, h2]
    · by_cases h2 : x ∈ intervalListUnion rest <;> simp [h1, h2]

lemma volume_intervalListUnion_sorted (L : List CInterval) (hL : IsSortedIntervals L) :
    (volume (intervalListUnion L)).toReal = 2 * totalHalf L := by
  have hae := sorted_list_sum_indicator_ae L hL
  have hint_I : ∀ I : CInterval, Integrable ((Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ))) volume := fun I =>
    (integrableOn_const (C := (1 : ℝ)) (s := Icc (I.center - I.half) (I.center + I.half))
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
  have hsum_int : ∀ M : List CInterval,
      (∫ x : ℝ, (M.map fun I => (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) x).sum) =
      2 * totalHalf M := by
    intro M
    induction M with
    | nil => simp [totalHalf]
    | cons I rest ihM =>
      simp only [List.map_cons, List.sum_cons, totalHalf]
      have hrest_int : Integrable (fun x : ℝ => (rest.map fun J => (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) x).sum) volume := by
        clear ihM
        induction rest with
        | nil => simpa using integrable_zero ℝ ℝ volume
        | cons J rs ihrs =>
          simp only [List.map_cons, List.sum_cons]
          exact (hint_I J).add ihrs
      rw [integral_add (hint_I I) hrest_int, ihM]
      have hI_val : (∫ x : ℝ, (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) x) = 2 * I.half := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [I.half_nonneg])]
        ring
      rw [hI_val]; ring
  have hlhs : (∫ x : ℝ, (intervalListUnion L).indicator (fun _ => (1 : ℝ)) x) = (volume (intervalListUnion L)).toReal := by
    rw [integral_indicator (measurableSet_intervalListUnion L), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  rw [← hlhs, ← integral_congr_ae hae, hsum_int L]

/-- Triple integral of indicators of three measurable sets `A, B, C ⊆ ℝ`. -/
noncomputable def tripleSet (A B C : Set ℝ) : ℝ :=
  ∫ u : ℝ, ∫ v : ℝ,
    A.indicator (fun _ => (1 : ℝ)) u *
    B.indicator (fun _ => (1 : ℝ)) v *
    C.indicator (fun _ => (1 : ℝ)) (u - v)

lemma tripleIntervalSum_eq_tripleSet (A B C : List CInterval)
    (hA : IsSortedIntervals A) (hB : IsSortedIntervals B) (hC : IsSortedIntervals C) :
    tripleIntervalSum A B C = tripleSet (intervalListUnion A) (intervalListUnion B) (intervalListUnion C) := by
  -- Use `sorted_list_sum_indicator_ae` and finite additivity of the double integral!
  have haA := sorted_list_sum_indicator_ae A hA
  have haB := sorted_list_sum_indicator_ae B hB
  have haC := sorted_list_sum_indicator_ae C hC
  have hint_triple : ∀ I J K : CInterval,
      Integrable (fun p : ℝ × ℝ =>
        (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
        (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2 *
        (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2))
        (volume.prod volume) := fun I J K => by
    have hbase := ((integrableOn_const (C := (1 : ℝ)) (s := Icc (I.center - I.half) (I.center + I.half))
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mul_prod
      ((integrableOn_const (C := (1 : ℝ)) (s := Icc (J.center - J.half) (J.center + J.half))
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc)
    refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
        ((measurable_const.indicator measurableSet_Icc).comp measurable_snd) |>.mul
        ((measurable_const.indicator measurableSet_Icc).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1),
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2)]
      exact (mul_le_mul_of_nonneg_left (by by_cases h : p.1 - p.2 ∈ Icc (K.center - K.half) (K.center + K.half) <;> simp [h])
        (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2))).trans_eq (mul_one _)
  -- Rewrite `tripleIntervalSum` as `∫ p : ℝ × ℝ, (∑ 1_I)(p.1) * (∑ 1_J)(p.2) * (∑ 1_K)(p.1 - p.2)`!
  have hlhs : tripleIntervalSum A B C =
      ∫ p : ℝ × ℝ,
        (A.map fun I => (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1).sum *
        (B.map fun J => (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2).sum *
        (C.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum
        ∂(volume.prod volume) := by
    have htriple_prod : ∀ I J K : CInterval,
        tripleInterval I.center I.half J.center J.half K.center K.half =
        ∫ p : ℝ × ℝ,
          (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
          (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2 *
          (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)
          ∂(volume.prod volume) := fun I J K => by
      rw [MeasureTheory.integral_prod _ (hint_triple I J K)]; rfl
    -- Direct triple induction on `A, B, C`!
    have hint_list : ∀ (A' B' C' : List CInterval),
        Integrable (fun p : ℝ × ℝ =>
          (A'.map fun I => (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1).sum *
          (B'.map fun J => (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2).sum *
          (C'.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum)
          (volume.prod volume) := by
      intro A' B' C'
      induction A' with
      | nil => simpa using integrable_zero (ℝ × ℝ) ℝ (volume.prod volume)
      | cons I As ihA =>
        have hI : Integrable (fun p : ℝ × ℝ =>
            (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
            (B'.map fun J => (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2).sum *
            (C'.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum)
            (volume.prod volume) := by
          clear ihA
          induction B' with
          | nil => simpa using integrable_zero (ℝ × ℝ) ℝ (volume.prod volume)
          | cons J Bs ihB =>
            have hIJ : Integrable (fun p : ℝ × ℝ =>
                (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
                (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2 *
                (C'.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum)
                (volume.prod volume) := by
              clear ihB
              induction C' with
              | nil => simpa using integrable_zero (ℝ × ℝ) ℝ (volume.prod volume)
              | cons K Cs ihC =>
                have hadd : Integrable (fun p : ℝ × ℝ =>
                    (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
                    (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2 *
                    (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2) +
                    (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
                    (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2 *
                    (Cs.map fun K' => (Icc (K'.center - K'.half) (K'.center + K'.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum)
                    (volume.prod volume) := (hint_triple I J K).add ihC
                exact hadd.congr (Eventually.of_forall fun p => by simp only [List.map_cons, List.sum_cons]; ring)
            have hadd : Integrable (fun p : ℝ × ℝ =>
                (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
                (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2 *
                (C'.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum +
                (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
                (Bs.map fun J' => (Icc (J'.center - J'.half) (J'.center + J'.half)).indicator (fun _ => (1 : ℝ)) p.2).sum *
                (C'.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum)
                (volume.prod volume) := hIJ.add ihB
            exact hadd.congr (Eventually.of_forall fun p => by simp only [List.map_cons, List.sum_cons]; ring)
        have hadd : Integrable (fun p : ℝ × ℝ =>
            (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
            (B'.map fun J => (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2).sum *
            (C'.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum +
            (As.map fun I' => (Icc (I'.center - I'.half) (I'.center + I'.half)).indicator (fun _ => (1 : ℝ)) p.1).sum *
            (B'.map fun J => (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2).sum *
            (C'.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum)
            (volume.prod volume) := hI.add ihA
        exact hadd.congr (Eventually.of_forall fun p => by simp only [List.map_cons, List.sum_cons]; ring)
    have hint_single : ∀ (I : CInterval) (B' C' : List CInterval),
        Integrable (fun p : ℝ × ℝ =>
          (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
          (B'.map fun J => (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2).sum *
          (C'.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum)
          (volume.prod volume) := fun I B' C' => by
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hint_list [I] B' C'
    have hint_pair : ∀ (I J : CInterval) (C' : List CInterval),
        Integrable (fun p : ℝ × ℝ =>
          (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
          (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2 *
          (C'.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum)
          (volume.prod volume) := fun I J C' => by
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hint_single I [J] C'
    clear haA haB haC hA hB hC
    induction A with
    | nil => simp [tripleIntervalSum]
    | cons I As ihA =>
      simp only [tripleIntervalSum, List.map_cons, List.sum_cons] at ihA ⊢
      rw [ihA]
      have hI_eq : (B.map fun J => (C.map fun K => tripleInterval I.center I.half J.center J.half K.center K.half).sum).sum =
          ∫ p : ℝ × ℝ,
            (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
            (B.map fun J => (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2).sum *
            (C.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum
            ∂(volume.prod volume) := by
        clear ihA
        induction B with
        | nil => simp
        | cons J Bs ihB =>
          simp only [List.map_cons, List.sum_cons]
          rw [ihB]
          have hIJ_eq : (C.map fun K => tripleInterval I.center I.half J.center J.half K.center K.half).sum =
              ∫ p : ℝ × ℝ,
                (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1 *
                (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2 *
                (C.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum
                ∂(volume.prod volume) := by
            clear ihB
            induction C with
            | nil => simp
            | cons K Cs ihC =>
              simp only [List.map_cons, List.sum_cons]
              rw [htriple_prod I J K, ihC, ← integral_add (hint_triple I J K) (hint_pair I J Cs)]
              refine integral_congr_ae (Eventually.of_forall fun p => by change _ + _ = _; ring)
          rw [hIJ_eq, ← integral_add (hint_pair I J C) (hint_single I Bs C)]
          refine integral_congr_ae (Eventually.of_forall fun p => by change _ + _ = _; ring)
      rw [hI_eq, ← integral_add (hint_single I B C) (hint_list As B C)]
      refine integral_congr_ae (Eventually.of_forall fun p => by change _ + _ = _; ring)
  -- Now replace the three sums by the three union indicators a.e. on `ℝ × ℝ`, and apply Fubini!
  have hprod_ae : (fun p : ℝ × ℝ =>
        (A.map fun I => (Icc (I.center - I.half) (I.center + I.half)).indicator (fun _ => (1 : ℝ)) p.1).sum *
        (B.map fun J => (Icc (J.center - J.half) (J.center + J.half)).indicator (fun _ => (1 : ℝ)) p.2).sum *
        (C.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum) =ᵐ[volume.prod volume]
      fun p : ℝ × ℝ =>
        (intervalListUnion A).indicator (fun _ => (1 : ℝ)) p.1 *
        (intervalListUnion B).indicator (fun _ => (1 : ℝ)) p.2 *
        (intervalListUnion C).indicator (fun _ => (1 : ℝ)) (p.1 - p.2) := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae_eq_comp haA
    have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae_eq_comp haB
    have hqmp_sub : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 - p.2) (volume.prod volume) volume := by
      have hsh : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) := by
        have hm_sh : Measurable (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) := (measurable_fst.sub measurable_snd).prodMk measurable_snd
        refine ⟨hm_sh, (Measure.prod_eq fun U V hU hV => ?_).symm⟩
        rw [Measure.map_apply hm_sh (hU.prod hV)]
        have hpre : (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) ⁻¹' (U ×ˢ V) = { p | p.2 ∈ V ∧ p.1 - p.2 ∈ U } := by ext p; simp [and_comm]
        rw [hpre, Measure.prod_apply_symm (hpre ▸ (hU.prod hV).preimage hm_sh)]
        have hind : (fun v : ℝ => volume { u : ℝ | v ∈ V ∧ u - v ∈ U }) = V.indicator (fun _ => volume U) := by
          funext v; by_cases hv : v ∈ V
          · rw [Set.indicator_of_mem hv]
            have : { u : ℝ | v ∈ V ∧ u - v ∈ U } = (fun u => u - v) ⁻¹' U := by ext u; simp [hv]
            rw [this]; exact (measurePreserving_sub_right (volume : Measure ℝ) v).measure_preimage hU.nullMeasurableSet
          · rw [Set.indicator_of_notMem hv]
            have : { u : ℝ | v ∈ V ∧ u - v ∈ U } = ∅ := by ext u; simp [hv]
            rw [this, measure_empty]
        change (∫⁻ v : ℝ, volume { u : ℝ | v ∈ V ∧ u - v ∈ U } ∂volume) = volume U * volume V
        rw [hind, lintegral_indicator hV, setLIntegral_const, mul_comm]
      exact (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp hsh.quasiMeasurePreserving
    have h3 : (fun p : ℝ × ℝ => (C.map fun K => (Icc (K.center - K.half) (K.center + K.half)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)).sum) =ᵐ[volume.prod volume]
        fun p : ℝ × ℝ => (intervalListUnion C).indicator (fun _ => (1 : ℝ)) (p.1 - p.2) :=
      Measure.QuasiMeasurePreserving.ae_eq_comp hqmp_sub haC
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    dsimp only [Function.comp_apply] at hp1 hp2 hp3
    rw [hp1, hp2, hp3]
  have hrhs_int : Integrable (fun p : ℝ × ℝ =>
      (intervalListUnion A).indicator (fun _ => (1 : ℝ)) p.1 *
      (intervalListUnion B).indicator (fun _ => (1 : ℝ)) p.2 *
      (intervalListUnion C).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) (volume.prod volume) := by
    have hfin : ∀ M : List CInterval, IsSortedIntervals M → volume (intervalListUnion M) < ⊤ := fun M hM => by
      have h1 : volume (intervalListUnion M) ≤ ∑' i : Fin M.length, volume (Icc (M[i].center - M[i].half) (M[i].center + M[i].half)) := by
        have hsub : intervalListUnion M ⊆ ⋃ i : Fin M.length, Icc (M[i].center - M[i].half) (M[i].center + M[i].half) := by
          intro x hx; simp only [intervalListUnion, mem_iUnion, exists_prop] at hx
          obtain ⟨I, hI, hxI⟩ := hx
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hI
          exact mem_iUnion.mpr ⟨i, hxI⟩
        exact (measure_mono hsub).trans (measure_iUnion_le _)
      refine lt_of_le_of_lt h1 ?_
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun i _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hbase := ((integrableOn_const (C := (1 : ℝ)) (s := intervalListUnion A) (hs := (hfin A hA).ne)).integrable_indicator
      (measurableSet_intervalListUnion A)).mul_prod
      ((integrableOn_const (C := (1 : ℝ)) (s := intervalListUnion B) (hs := (hfin B hB).ne)).integrable_indicator
        (measurableSet_intervalListUnion B))
    refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((measurable_const.indicator (measurableSet_intervalListUnion A)).comp measurable_fst).mul
        ((measurable_const.indicator (measurableSet_intervalListUnion B)).comp measurable_snd) |>.mul
        ((measurable_const.indicator (measurableSet_intervalListUnion C)).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1),
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2)]
      exact (mul_le_mul_of_nonneg_left (by by_cases h : p.1 - p.2 ∈ intervalListUnion C <;> simp [h])
        (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2))).trans_eq (mul_one _)
  rw [hlhs, integral_congr_ae hprod_ae, MeasureTheory.integral_prod _ hrhs_int]
  rfl

/-- **1D Riesz Rearrangement for Arbitrary Finite-Measure Measurable Sets (`riesz_1d_sets`):**
For any measurable sets `A, B, C ⊆ ℝ` with finite Lebesgue measure,
`tripleSet A B C ≤ tripleSet (Icc (-a) a) (Icc (-b) b) (Icc (-c) c)`
where `2a = vol(A)`, `2b = vol(B)`, `2c = vol(C)`. -/
theorem riesz_1d_sets {A B C : Set ℝ}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hCm : MeasurableSet C)
    (hAfin : volume A < ⊤) (hBfin : volume B < ⊤) (hCfin : volume C < ⊤) :
    tripleSet A B C ≤
      tripleInterval 0 ((volume A).toReal / 2) 0 ((volume B).toReal / 2) 0 ((volume C).toReal / 2) := by
  -- Helper: any finite-measure measurable set `S ⊆ ℝ` can be approximated from inside by a compact `K ⊆ S`
  -- covered by a sorted list `L` with `K ⊆ union(L)` and `2 * totalHalf L ≤ (volume S).toReal + ε`!
  have happrox : ∀ {S : Set ℝ}, MeasurableSet S → volume S < ⊤ → ∀ ε : ℝ, 0 < ε →
      ∃ (K : Set ℝ) (L : List CInterval),
        IsCompact K ∧ K ⊆ S ∧ (volume (S \ K)).toReal < ε ∧
        IsSortedIntervals L ∧ K ⊆ intervalListUnion L ∧
        2 * totalHalf L ≤ (volume S).toReal + ε := by
    intro S hSm hSfin ε hε
    obtain ⟨K, hKS, hKc, hSK⟩ := hSm.exists_isCompact_diff_lt hSfin.ne (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    obtain ⟨U, hKU, hUo, hUvol⟩ := K.exists_isOpen_lt_add
      (lt_of_le_of_lt (measure_mono hKS) hSfin).ne (ENNReal.ofReal_pos.mpr hε).ne'
    -- Every `x ∈ K ⊆ U` has an open interval `Ioo (x - r) (x + r)` with closed `Icc (x - r/2) (x + r/2) ⊆ U`!
    have hcov : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Icc (x - r) (x + r) ⊆ U := fun x hx => by
      obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hUo x (hKU hx)
      refine ⟨r / 2, half_pos hr_pos, fun y hy => hr ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    choose r hr_pos hr_sub using hcov
    have hopen_cov : K ⊆ ⋃ x : K, Ioo (x.1 - r x.1 x.2) (x.1 + r x.1 x.2) := fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun x : K => Ioo (x.1 - r x.1 x.2) (x.1 + r x.1 x.2))
      (fun _ => isOpen_Ioo) hopen_cov
    let rawL : List CInterval := t.toList.map fun x => ⟨x.1, r x.1 x.2, (hr_pos x.1 x.2).le⟩
    let L := mergeOverlapping rawL
    obtain ⟨hL_sort, hL_union⟩ := mergeOverlapping_props rawL
    have hK_sub_L : K ⊆ intervalListUnion L := by
      rw [hL_union]
      intro y hy
      have hy' := ht hy
      simp only [mem_iUnion, exists_prop] at hy'
      obtain ⟨x, hxt, hyx⟩ := hy'
      simp only [intervalListUnion, rawL, mem_iUnion, exists_prop, List.mem_map, Finset.mem_toList]
      exact ⟨⟨x.1, r x.1 x.2, (hr_pos x.1 x.2).le⟩, ⟨x, hxt, rfl⟩, hyx.1.le, hyx.2.le⟩
    have hL_sub_U : intervalListUnion L ⊆ U := by
      rw [hL_union]
      intro y hy
      simp only [intervalListUnion, rawL, mem_iUnion, exists_prop, List.mem_map, Finset.mem_toList] at hy
      obtain ⟨_, ⟨x, _, rfl⟩, hyx⟩ := hy
      exact hr_sub x.1 x.2 hyx
    have hvol_L : 2 * totalHalf L ≤ (volume S).toReal + ε := by
      rw [← volume_intervalListUnion_sorted L hL_sort]
      have h1 : volume (intervalListUnion L) ≤ volume U := measure_mono hL_sub_U
      have h2 : volume U < volume S + ENNReal.ofReal ε :=
        lt_of_lt_of_le hUvol (add_le_add (measure_mono hKS) le_rfl)
      have h3 : (volume (intervalListUnion L)).toReal ≤ (volume S + ENNReal.ofReal ε).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSfin.ne, ENNReal.ofReal_ne_top⟩) (h1.trans h2.le)
      rwa [ENNReal.toReal_add hSfin.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h3
    have hdiff_lt : (volume (S \ K)).toReal < ε := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hSK
      rw [ENNReal.toReal_ofReal (half_pos hε).le] at h1
      linarith
    exact ⟨K, L, hKc, hKS, hdiff_lt, hL_sort, hK_sub_L, hvol_L⟩
  -- Helper: `tripleSet` is monotone in each set, and bounded by `vol(S₁) * vol(S₂)`!
  have htriple_mono : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : Set ℝ},
      MeasurableSet A₁ → MeasurableSet A₂ → MeasurableSet B₁ → MeasurableSet B₂ → MeasurableSet C₁ → MeasurableSet C₂ →
      volume A₂ < ⊤ → volume B₂ < ⊤ → A₁ ⊆ A₂ → B₁ ⊆ B₂ → C₁ ⊆ C₂ →
      tripleSet A₁ B₁ C₁ ≤ tripleSet A₂ B₂ C₂ := by
    intro A₁ A₂ B₁ B₂ C₁ C₂ hA₁ hA₂ hB₁ hB₂ hC₁ hC₂ hA₂f hB₂f hA hB hC
    have hint : ∀ {X Y Z : Set ℝ}, MeasurableSet X → MeasurableSet Y → MeasurableSet Z →
        volume X < ⊤ → volume Y < ⊤ →
        Integrable (fun p : ℝ × ℝ => X.indicator (fun _ => (1 : ℝ)) p.1 * Y.indicator (fun _ => (1 : ℝ)) p.2 *
          Z.indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) (volume.prod volume) := fun {X Y Z} hX hY hZ hXf hYf => by
      have hbase := ((integrableOn_const (C := (1 : ℝ)) (s := X) (hs := hXf.ne)).integrable_indicator hX).mul_prod
        ((integrableOn_const (C := (1 : ℝ)) (s := Y) (hs := hYf.ne)).integrable_indicator hY)
      refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (((measurable_const.indicator hX).comp measurable_fst).mul
          ((measurable_const.indicator hY).comp measurable_snd) |>.mul
          ((measurable_const.indicator hZ).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1),
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2)]
        exact (mul_le_mul_of_nonneg_left (by by_cases h : p.1 - p.2 ∈ Z <;> simp [h])
          (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2))).trans_eq (mul_one _)
    unfold tripleSet
    rw [← MeasureTheory.integral_prod _ (hint hA₁ hB₁ hC₁ (lt_of_le_of_lt (measure_mono hA) hA₂f) (lt_of_le_of_lt (measure_mono hB) hB₂f)),
      ← MeasureTheory.integral_prod _ (hint hA₂ hB₂ hC₂ hA₂f hB₂f)]
    refine integral_mono (hint hA₁ hB₁ hC₁ (lt_of_le_of_lt (measure_mono hA) hA₂f) (lt_of_le_of_lt (measure_mono hB) hB₂f))
      (hint hA₂ hB₂ hC₂ hA₂f hB₂f) fun p => ?_
    have hi : ∀ {S₁ S₂ : Set ℝ}, S₁ ⊆ S₂ → ∀ x : ℝ, S₁.indicator (fun _ => (1 : ℝ)) x ≤ S₂.indicator (fun _ => (1 : ℝ)) x :=
      fun {S₁ S₂} hS x => by by_cases h1 : x ∈ S₁; simp [h1, hS h1]; simp [h1]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    exact mul_le_mul (mul_le_mul (hi hA p.1) (hi hB p.2) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1)) (hi hC (p.1 - p.2))
      (Set.indicator_nonneg (fun _ _ => zero_le_one) (p.1 - p.2))
      (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2))
  -- Difference bound: `tripleSet A B C - tripleSet K_A K_B K_C ≤ (vol(A\K_A) * vol(B) + vol(A) * vol(B\K_B) + vol(A) * vol(C\K_C))`!
  have htriple_diff : ∀ {KA KB KC : Set ℝ},
      MeasurableSet KA → MeasurableSet KB → MeasurableSet KC → KA ⊆ A → KB ⊆ B → KC ⊆ C →
      tripleSet A B C - tripleSet KA KB KC ≤
        (volume (A \ KA)).toReal * (volume B).toReal +
        (volume A).toReal * (volume (B \ KB)).toReal +
        (volume A).toReal * (volume (C \ KC)).toReal := by
    intro KA KB KC hKA hKB hKC hsubA hsubB hsubC
    have hint : ∀ {X Y Z : Set ℝ}, MeasurableSet X → MeasurableSet Y → MeasurableSet Z →
        volume X < ⊤ → volume Y < ⊤ →
        Integrable (fun p : ℝ × ℝ => X.indicator (fun _ => (1 : ℝ)) p.1 * Y.indicator (fun _ => (1 : ℝ)) p.2 *
          Z.indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) (volume.prod volume) := fun {X Y Z} hX hY hZ hXf hYf => by
      have hbase := ((integrableOn_const (C := (1 : ℝ)) (s := X) (hs := hXf.ne)).integrable_indicator hX).mul_prod
        ((integrableOn_const (C := (1 : ℝ)) (s := Y) (hs := hYf.ne)).integrable_indicator hY)
      refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (((measurable_const.indicator hX).comp measurable_fst).mul
          ((measurable_const.indicator hY).comp measurable_snd) |>.mul
          ((measurable_const.indicator hZ).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1),
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2)]
        exact (mul_le_mul_of_nonneg_left (by by_cases h : p.1 - p.2 ∈ Z <;> simp [h])
          (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2))).trans_eq (mul_one _)
    have hKAf : volume KA < ⊤ := lt_of_le_of_lt (measure_mono hsubA) hAfin
    have hKBf : volume KB < ⊤ := lt_of_le_of_lt (measure_mono hsubB) hBfin
    have hDAf : volume (A \ KA) < ⊤ := lt_of_le_of_lt (measure_mono diff_subset) hAfin
    have hDBf : volume (B \ KB) < ⊤ := lt_of_le_of_lt (measure_mono diff_subset) hBfin
    have hDCf : volume (C \ KC) < ⊤ := lt_of_le_of_lt (measure_mono diff_subset) hCfin
    -- Dominate `1_A(u)1_B(v)1_C(u-v) - 1_KA(u)1_KB(v)1_KC(u-v) ≤ 1_{A\KA}(u)1_B(v) + 1_A(u)1_{B\KB}(v) + 1_A(u)1_{C\KC}(u-v)`!
    have h1 := ((integrableOn_const (C := (1 : ℝ)) (s := A \ KA) (hs := hDAf.ne)).integrable_indicator (hAm.diff hKA)).mul_prod
      ((integrableOn_const (C := (1 : ℝ)) (s := B) (hs := hBfin.ne)).integrable_indicator hBm)
    have h2 := ((integrableOn_const (C := (1 : ℝ)) (s := A) (hs := hAfin.ne)).integrable_indicator hAm).mul_prod
      ((integrableOn_const (C := (1 : ℝ)) (s := B \ KB) (hs := hDBf.ne)).integrable_indicator (hBm.diff hKB))
    have h3 : Integrable (fun p : ℝ × ℝ => A.indicator (fun _ => (1 : ℝ)) p.1 * (C \ KC).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) (volume.prod volume) := by
      have hsh : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.1 - p.2)) (volume.prod volume) (volume.prod volume) := by
        have hm : Measurable (fun p : ℝ × ℝ => (p.1, p.1 - p.2)) := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
        refine ⟨hm, (Measure.prod_eq fun U V hU hV => ?_).symm⟩
        rw [Measure.map_apply hm (hU.prod hV)]
        have hpre : (fun p : ℝ × ℝ => (p.1, p.1 - p.2)) ⁻¹' (U ×ˢ V) = { p | p.1 ∈ U ∧ p.1 - p.2 ∈ V } := by ext p; simp
        rw [hpre, Measure.prod_apply (hpre ▸ (hU.prod hV).preimage hm)]
        have hind : (fun u : ℝ => volume { v : ℝ | u ∈ U ∧ u - v ∈ V }) = U.indicator (fun _ => volume V) := by
          funext u; by_cases hu : u ∈ U
          · rw [Set.indicator_of_mem hu]
            have : { v : ℝ | u ∈ U ∧ u - v ∈ V } = (fun v => u - v) ⁻¹' V := by ext v; simp [hu]
            rw [this]; exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) u).measure_preimage hV.nullMeasurableSet
          · rw [Set.indicator_of_notMem hu]
            have : { v : ℝ | u ∈ U ∧ u - v ∈ V } = ∅ := by ext v; simp [hu]
            rw [this, measure_empty]
        change (∫⁻ u : ℝ, volume { v : ℝ | u ∈ U ∧ u - v ∈ V } ∂volume) = volume U * volume V
        rw [hind, lintegral_indicator hU, setLIntegral_const, mul_comm]
      have hbase := ((integrableOn_const (C := (1 : ℝ)) (s := A) (hs := hAfin.ne)).integrable_indicator hAm).mul_prod
        ((integrableOn_const (C := (1 : ℝ)) (s := C \ KC) (hs := hDCf.ne)).integrable_indicator (hCm.diff hKC))
      have heq : (fun p : ℝ × ℝ => (p.1, p.1 - p.2)) =
          MeasurableEquiv.mk ⟨fun p => (p.1, p.1 - p.2), fun q => (q.1, q.1 - q.2),
            fun ⟨u, v⟩ => by simp, fun ⟨u, v⟩ => by simp⟩
            (measurable_fst.prodMk (measurable_fst.sub measurable_snd))
            (measurable_fst.prodMk (measurable_fst.sub measurable_snd)) := rfl
      exact (hsh.integrable_comp_emb (MeasurableEquiv.measurableEmbedding ⟨⟨fun p => (p.1, p.1 - p.2), fun q => (q.1, q.1 - q.2),
        fun ⟨u, v⟩ => by simp, fun ⟨u, v⟩ => by simp⟩,
        measurable_fst.prodMk (measurable_fst.sub measurable_snd),
        measurable_fst.prodMk (measurable_fst.sub measurable_snd)⟩)).mpr hbase
    have hval1 : (∫ p : ℝ × ℝ, (A \ KA).indicator (fun _ => (1 : ℝ)) p.1 * B.indicator (fun _ => (1 : ℝ)) p.2 ∂(volume.prod volume)) =
        (volume (A \ KA)).toReal * (volume B).toReal := by
      rw [MeasureTheory.integral_prod_mul]
      simp only [integral_indicator (hAm.diff hKA), integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hval2 : (∫ p : ℝ × ℝ, A.indicator (fun _ => (1 : ℝ)) p.1 * (B \ KB).indicator (fun _ => (1 : ℝ)) p.2 ∂(volume.prod volume)) =
        (volume A).toReal * (volume (B \ KB)).toReal := by
      rw [MeasureTheory.integral_prod_mul]
      simp only [integral_indicator hAm, integral_indicator (hBm.diff hKB), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hval3 : (∫ p : ℝ × ℝ, A.indicator (fun _ => (1 : ℝ)) p.1 * (C \ KC).indicator (fun _ => (1 : ℝ)) (p.1 - p.2) ∂(volume.prod volume)) =
        (volume A).toReal * (volume (C \ KC)).toReal := by
      rw [MeasureTheory.integral_prod _ h3]
      have hinner : ∀ u : ℝ, (∫ v : ℝ, A.indicator (fun _ => (1 : ℝ)) u * (C \ KC).indicator (fun _ => (1 : ℝ)) (u - v)) =
          A.indicator (fun _ => (1 : ℝ)) u * (volume (C \ KC)).toReal := fun u => by
        rw [integral_const_mul, integral_sub_left_eq_self ((C \ KC).indicator (fun _ => (1 : ℝ))) volume u,
          integral_indicator (hCm.diff hKC), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      simp_rw [hinner, integral_mul_const]
      rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have h12 : Integrable (fun p : ℝ × ℝ =>
        (A \ KA).indicator (fun _ => (1 : ℝ)) p.1 * B.indicator (fun _ => (1 : ℝ)) p.2 +
        A.indicator (fun _ => (1 : ℝ)) p.1 * (B \ KB).indicator (fun _ => (1 : ℝ)) p.2) (volume.prod volume) := h1.add h2
    unfold tripleSet
    rw [← MeasureTheory.integral_prod _ (hint hAm hBm hCm hAfin hBfin),
      ← MeasureTheory.integral_prod _ (hint hKA hKB hKC hKAf hKBf),
      ← integral_sub (hint hAm hBm hCm hAfin hBfin) (hint hKA hKB hKC hKAf hKBf),
      ← hval1, ← hval2, ← hval3, ← integral_add h1 h2, ← integral_add h12 h3]
    refine integral_mono ((hint hAm hBm hCm hAfin hBfin).sub (hint hKA hKB hKC hKAf hKBf)) (h12.add h3) fun p => ?_
    by_cases hA1 : p.1 ∈ A <;> by_cases hB1 : p.2 ∈ B <;> by_cases hC1 : p.1 - p.2 ∈ C <;>
    by_cases hKA1 : p.1 ∈ KA <;> by_cases hKB1 : p.2 ∈ KB <;> by_cases hKC1 : p.1 - p.2 ∈ KC <;>
    simp [hA1, hB1, hC1, hKA1, hKB1, hKC1] <;>
    (try exfalso; exact hA1 (hsubA hKA1)) <;>
    (try exfalso; exact hB1 (hsubB hKB1)) <;>
    (try exfalso; exact hC1 (hsubC hKC1))
  -- Now prove `tripleSet A B C ≤ tripleInterval 0 a 0 b 0 c` by showing it holds `+ δ` for every `δ > 0`!
  set a := (volume A).toReal / 2
  set b := (volume B).toReal / 2
  set c := (volume C).toReal / 2
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set M0 := (volume A).toReal + (volume B).toReal + (volume C).toReal + 1
  have hM0_pos : 0 < M0 := by positivity
  set ε := min 1 (δ / (10 * M0))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le : ε ≤ δ / (10 * M0) := min_le_right _ _
  obtain ⟨KA, LA, hKAc, hKAs, hKAd, hLAs, hKA_sub, hLA_vol⟩ := happrox hAm hAfin ε hε_pos
  obtain ⟨KB, LB, hKBc, hKBs, hKBd, hLBs, hKB_sub, hLB_vol⟩ := happrox hBm hBfin ε hε_pos
  obtain ⟨KC, LC, hKCc, hKCs, hKCd, hLCs, hKC_sub, hLC_vol⟩ := happrox hCm hCfin ε hε_pos
  have hstep1 := htriple_diff hKAc.measurableSet hKBc.measurableSet hKCc.measurableSet hKAs hKBs hKCs
  have hstep2 : tripleSet KA KB KC ≤ tripleSet (intervalListUnion LA) (intervalListUnion LB) (intervalListUnion LC) := by
    have hfinL : ∀ M : List CInterval, IsSortedIntervals M → volume (intervalListUnion M) < ⊤ := fun M hM => by
      have hsub : intervalListUnion M ⊆ ⋃ i : Fin M.length, Icc (M[i].center - M[i].half) (M[i].center + M[i].half) := by
        intro x hx; simp only [intervalListUnion, mem_iUnion, exists_prop] at hx
        obtain ⟨I, hI, hxI⟩ := hx; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hI; exact mem_iUnion.mpr ⟨i, hxI⟩
      refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_iUnion_le _)) ?_
      rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun i _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    exact htriple_mono hKAc.measurableSet (measurableSet_intervalListUnion LA)
      hKBc.measurableSet (measurableSet_intervalListUnion LB)
      hKCc.measurableSet (measurableSet_intervalListUnion LC)
      (hfinL LA hLAs) (hfinL LB hLBs) hKA_sub hKB_sub hKC_sub
  have hstep3 : tripleSet (intervalListUnion LA) (intervalListUnion LB) (intervalListUnion LC) ≤
      tripleInterval 0 (totalHalf LA) 0 (totalHalf LB) 0 (totalHalf LC) := by
    rw [← tripleIntervalSum_eq_tripleSet LA LB LC hLAs hLBs hLCs]
    exact riesz_1d_interval_lists LA LB LC hLAs hLBs hLCs
  -- Monotonicity of `tripleInterval 0 r₁ 0 r₂ 0 r₃` in `r₁, r₂, r₃` + Lipschitz bound for `+ ε/2`!
  have hstep4 : tripleInterval 0 (totalHalf LA) 0 (totalHalf LB) 0 (totalHalf LC) ≤
      tripleInterval 0 (a + ε / 2) 0 (b + ε / 2) 0 (c + ε / 2) := by
    have hrA : totalHalf LA ≤ a + ε / 2 := by dsimp only [a]; linarith
    have hrB : totalHalf LB ≤ b + ε / 2 := by dsimp only [b]; linarith
    have hrC : totalHalf LC ≤ c + ε / 2 := by dsimp only [c]; linarith
    change tripleSet (Icc (0 - totalHalf LA) (0 + totalHalf LA)) (Icc (0 - totalHalf LB) (0 + totalHalf LB))
      (Icc (0 - totalHalf LC) (0 + totalHalf LC)) ≤
      tripleSet (Icc (0 - (a + ε / 2)) (0 + (a + ε / 2))) (Icc (0 - (b + ε / 2)) (0 + (b + ε / 2)))
      (Icc (0 - (c + ε / 2)) (0 + (c + ε / 2)))
    exact htriple_mono measurableSet_Icc measurableSet_Icc measurableSet_Icc measurableSet_Icc
      measurableSet_Icc measurableSet_Icc
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (Icc_subset_Icc (by linarith) (by linarith))
      (Icc_subset_Icc (by linarith) (by linarith))
      (Icc_subset_Icc (by linarith) (by linarith))
  have hstep5 : tripleInterval 0 (a + ε / 2) 0 (b + ε / 2) 0 (c + ε / 2) - tripleInterval 0 a 0 b 0 c ≤
      ε * (2 * b + ε) + (2 * a + ε) * ε + (2 * a + ε) * ε := by
    -- Reuse the exact same set-difference bound on `Icc (-(a+ε/2)) (a+ε/2)` vs `Icc (-a) a`!
    have ha_nn : 0 ≤ a := by positivity
    have hb_nn : 0 ≤ b := by positivity
    have hc_nn : 0 ≤ c := by positivity
    -- Direct integral bound: `(Icc (-r') r') \ (Icc (-r) r)` has measure `2(r' - r) = ε`!
    set A' := Icc (0 - (a + ε / 2)) (0 + (a + ε / 2))
    set B' := Icc (0 - (b + ε / 2)) (0 + (b + ε / 2))
    set C' := Icc (0 - (c + ε / 2)) (0 + (c + ε / 2))
    set A0 := Icc (0 - a) (0 + a)
    set B0 := Icc (0 - b) (0 + b)
    set C0 := Icc (0 - c) (0 + c)
    have hvol_diff : ∀ r : ℝ, 0 ≤ r → (volume (Icc (0 - (r + ε / 2)) (0 + (r + ε / 2)) \ Icc (0 - r) (0 + r))).toReal = ε := fun r hr => by
      rw [measure_sdiff (Icc_subset_Icc (by linarith) (by linarith)) measurableSet_Icc.nullMeasurableSet
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top),
        Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_ofReal (by linarith)) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
    -- Apply `tripleSet` difference bound to `A', B', C'` and `A0, B0, C0`!
    have hint_p : ∀ {X Y Z : Set ℝ}, MeasurableSet X → MeasurableSet Y → MeasurableSet Z →
        volume X < ⊤ → volume Y < ⊤ →
        Integrable (fun p : ℝ × ℝ => X.indicator (fun _ => (1 : ℝ)) p.1 * Y.indicator (fun _ => (1 : ℝ)) p.2 *
          Z.indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) (volume.prod volume) := fun {X Y Z} hX hY hZ hXf hYf => by
      have hbase := ((integrableOn_const (C := (1 : ℝ)) (s := X) (hs := hXf.ne)).integrable_indicator hX).mul_prod
        ((integrableOn_const (C := (1 : ℝ)) (s := Y) (hs := hYf.ne)).integrable_indicator hY)
      refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (((measurable_const.indicator hX).comp measurable_fst).mul
          ((measurable_const.indicator hY).comp measurable_snd) |>.mul
          ((measurable_const.indicator hZ).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1),
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2)]
        exact (mul_le_mul_of_nonneg_left (by by_cases h : p.1 - p.2 ∈ Z <;> simp [h])
          (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2))).trans_eq (mul_one _)
    have hA'f : volume A' < ⊤ := by dsimp only [A']; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hB'f : volume B' < ⊤ := by dsimp only [B']; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hC'f : volume C' < ⊤ := by dsimp only [C']; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hA0f : volume A0 < ⊤ := by dsimp only [A0]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hB0f : volume B0 < ⊤ := by dsimp only [B0]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have h1 := ((integrableOn_const (C := (1 : ℝ)) (s := A' \ A0) (hs := (lt_of_le_of_lt (measure_mono diff_subset) hA'f).ne)).integrable_indicator
      (measurableSet_Icc.diff measurableSet_Icc)).mul_prod
      ((integrableOn_const (C := (1 : ℝ)) (s := B') (hs := hB'f.ne)).integrable_indicator measurableSet_Icc)
    have h2 := ((integrableOn_const (C := (1 : ℝ)) (s := A') (hs := hA'f.ne)).integrable_indicator measurableSet_Icc).mul_prod
      ((integrableOn_const (C := (1 : ℝ)) (s := B' \ B0) (hs := (lt_of_le_of_lt (measure_mono diff_subset) hB'f).ne)).integrable_indicator
        (measurableSet_Icc.diff measurableSet_Icc))
    have h3 : Integrable (fun p : ℝ × ℝ => A'.indicator (fun _ => (1 : ℝ)) p.1 * (C' \ C0).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) (volume.prod volume) := by
      have hsh : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.1 - p.2)) (volume.prod volume) (volume.prod volume) := by
        have hm : Measurable (fun p : ℝ × ℝ => (p.1, p.1 - p.2)) := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
        refine ⟨hm, (Measure.prod_eq fun U V hU hV => ?_).symm⟩
        rw [Measure.map_apply hm (hU.prod hV)]
        have hpre : (fun p : ℝ × ℝ => (p.1, p.1 - p.2)) ⁻¹' (U ×ˢ V) = { p | p.1 ∈ U ∧ p.1 - p.2 ∈ V } := by ext p; simp
        rw [hpre, Measure.prod_apply (hpre ▸ (hU.prod hV).preimage hm)]
        have hind : (fun u : ℝ => volume { v : ℝ | u ∈ U ∧ u - v ∈ V }) = U.indicator (fun _ => volume V) := by
          funext u; by_cases hu : u ∈ U
          · rw [Set.indicator_of_mem hu]
            have : { v : ℝ | u ∈ U ∧ u - v ∈ V } = (fun v => u - v) ⁻¹' V := by ext v; simp [hu]
            rw [this]; exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) u).measure_preimage hV.nullMeasurableSet
          · rw [Set.indicator_of_notMem hu]
            have : { v : ℝ | u ∈ U ∧ u - v ∈ V } = ∅ := by ext v; simp [hu]
            rw [this, measure_empty]
        change (∫⁻ u : ℝ, volume { v : ℝ | u ∈ U ∧ u - v ∈ V } ∂volume) = volume U * volume V
        rw [hind, lintegral_indicator hU, setLIntegral_const, mul_comm]
      have hbase := ((integrableOn_const (C := (1 : ℝ)) (s := A') (hs := hA'f.ne)).integrable_indicator measurableSet_Icc).mul_prod
        ((integrableOn_const (C := (1 : ℝ)) (s := C' \ C0) (hs := (lt_of_le_of_lt (measure_mono diff_subset) hC'f).ne)).integrable_indicator
          (measurableSet_Icc.diff measurableSet_Icc))
      exact (hsh.integrable_comp_emb (MeasurableEquiv.measurableEmbedding ⟨⟨fun p => (p.1, p.1 - p.2), fun q => (q.1, q.1 - q.2),
        fun ⟨u, v⟩ => by simp, fun ⟨u, v⟩ => by simp⟩,
        measurable_fst.prodMk (measurable_fst.sub measurable_snd),
        measurable_fst.prodMk (measurable_fst.sub measurable_snd)⟩)).mpr hbase
    have hvalA' : (volume A').toReal = 2 * a + ε := by dsimp only [A']; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hvalB' : (volume B').toReal = 2 * b + ε := by dsimp only [B']; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hv1 : (∫ p : ℝ × ℝ, (A' \ A0).indicator (fun _ => (1 : ℝ)) p.1 * B'.indicator (fun _ => (1 : ℝ)) p.2 ∂(volume.prod volume)) = ε * (2 * b + ε) := by
      rw [MeasureTheory.integral_prod_mul, integral_indicator (measurableSet_Icc.diff measurableSet_Icc),
        integral_indicator measurableSet_Icc, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        Measure.real, Measure.real, hvol_diff a ha_nn, hvalB']
    have hv2 : (∫ p : ℝ × ℝ, A'.indicator (fun _ => (1 : ℝ)) p.1 * (B' \ B0).indicator (fun _ => (1 : ℝ)) p.2 ∂(volume.prod volume)) = (2 * a + ε) * ε := by
      rw [MeasureTheory.integral_prod_mul, integral_indicator measurableSet_Icc,
        integral_indicator (measurableSet_Icc.diff measurableSet_Icc), setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        Measure.real, Measure.real, hvalA', hvol_diff b hb_nn]
    have hv3 : (∫ p : ℝ × ℝ, A'.indicator (fun _ => (1 : ℝ)) p.1 * (C' \ C0).indicator (fun _ => (1 : ℝ)) (p.1 - p.2) ∂(volume.prod volume)) = (2 * a + ε) * ε := by
      rw [MeasureTheory.integral_prod _ h3]
      have hinner : ∀ u : ℝ, (∫ v : ℝ, A'.indicator (fun _ => (1 : ℝ)) u * (C' \ C0).indicator (fun _ => (1 : ℝ)) (u - v)) =
          A'.indicator (fun _ => (1 : ℝ)) u * ε := fun u => by
        rw [integral_const_mul, integral_sub_left_eq_self ((C' \ C0).indicator (fun _ => (1 : ℝ))) volume u,
          integral_indicator (measurableSet_Icc.diff measurableSet_Icc), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, hvol_diff c hc_nn]
      simp_rw [hinner, integral_mul_const]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvalA']
    have h12 : Integrable (fun p : ℝ × ℝ =>
        (A' \ A0).indicator (fun _ => (1 : ℝ)) p.1 * B'.indicator (fun _ => (1 : ℝ)) p.2 +
        A'.indicator (fun _ => (1 : ℝ)) p.1 * (B' \ B0).indicator (fun _ => (1 : ℝ)) p.2) (volume.prod volume) := h1.add h2
    have hrhs_eq : (∫ p : ℝ × ℝ,
        ((A' \ A0).indicator (fun _ => (1 : ℝ)) p.1 * B'.indicator (fun _ => (1 : ℝ)) p.2 +
          A'.indicator (fun _ => (1 : ℝ)) p.1 * (B' \ B0).indicator (fun _ => (1 : ℝ)) p.2) +
          A'.indicator (fun _ => (1 : ℝ)) p.1 * (C' \ C0).indicator (fun _ => (1 : ℝ)) (p.1 - p.2) ∂(volume.prod volume)) =
        ε * (2 * b + ε) + (2 * a + ε) * ε + (2 * a + ε) * ε := by
      rw [integral_add h12 h3, integral_add h1 h2, hv1, hv2, hv3]
    change tripleSet A' B' C' - tripleSet A0 B0 C0 ≤ _
    unfold tripleSet
    rw [← MeasureTheory.integral_prod _ (hint_p measurableSet_Icc measurableSet_Icc measurableSet_Icc hA'f hB'f),
      ← MeasureTheory.integral_prod _ (hint_p measurableSet_Icc measurableSet_Icc measurableSet_Icc hA0f hB0f),
      ← integral_sub (hint_p measurableSet_Icc measurableSet_Icc measurableSet_Icc hA'f hB'f)
        (hint_p measurableSet_Icc measurableSet_Icc measurableSet_Icc hA0f hB0f),
      ← hrhs_eq]
    refine integral_mono ((hint_p measurableSet_Icc measurableSet_Icc measurableSet_Icc hA'f hB'f).sub
      (hint_p measurableSet_Icc measurableSet_Icc measurableSet_Icc hA0f hB0f)) (h12.add h3) fun p => ?_
    have hsubA' : A0 ⊆ A' := Icc_subset_Icc (by linarith) (by linarith)
    have hsubB' : B0 ⊆ B' := Icc_subset_Icc (by linarith) (by linarith)
    have hsubC' : C0 ⊆ C' := Icc_subset_Icc (by linarith) (by linarith)
    have hdiff_ind : ∀ {X Y : Set ℝ}, Y ⊆ X → ∀ x : ℝ,
        (X \ Y).indicator (fun _ => (1 : ℝ)) x = X.indicator (fun _ => (1 : ℝ)) x - Y.indicator (fun _ => (1 : ℝ)) x := by
      intro X Y hYX x
      by_cases hX : x ∈ X <;> by_cases hY : x ∈ Y <;> simp [hX, hY]
      exact absurd (hYX hY) hX
    have hind_01 : ∀ (X : Set ℝ) (x : ℝ), 0 ≤ X.indicator (fun _ => (1 : ℝ)) x ∧ X.indicator (fun _ => (1 : ℝ)) x ≤ 1 :=
      fun X x => ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) x, by by_cases h : x ∈ X <;> simp [h]⟩
    have hind_le : ∀ {X Y : Set ℝ}, Y ⊆ X → ∀ x : ℝ, Y.indicator (fun _ => (1 : ℝ)) x ≤ X.indicator (fun _ => (1 : ℝ)) x :=
      fun {X Y} hYX x => by by_cases hY : x ∈ Y; simp [hY, hYX hY]; simp [hY, Set.indicator_nonneg (fun _ _ => zero_le_one) x]
    change A'.indicator (fun _ => (1 : ℝ)) p.1 * B'.indicator (fun _ => (1 : ℝ)) p.2 * C'.indicator (fun _ => (1 : ℝ)) (p.1 - p.2) -
        A0.indicator (fun _ => (1 : ℝ)) p.1 * B0.indicator (fun _ => (1 : ℝ)) p.2 * C0.indicator (fun _ => (1 : ℝ)) (p.1 - p.2) ≤
      (A' \ A0).indicator (fun _ => (1 : ℝ)) p.1 * B'.indicator (fun _ => (1 : ℝ)) p.2 +
      A'.indicator (fun _ => (1 : ℝ)) p.1 * (B' \ B0).indicator (fun _ => (1 : ℝ)) p.2 +
      A'.indicator (fun _ => (1 : ℝ)) p.1 * (C' \ C0).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)
    rw [hdiff_ind hsubA' p.1, hdiff_ind hsubB' p.2, hdiff_ind hsubC' (p.1 - p.2)]
    set x1 := A'.indicator (fun _ => (1 : ℝ)) p.1
    set y1 := B'.indicator (fun _ => (1 : ℝ)) p.2
    set z1 := C'.indicator (fun _ => (1 : ℝ)) (p.1 - p.2)
    set x0 := A0.indicator (fun _ => (1 : ℝ)) p.1
    set y0 := B0.indicator (fun _ => (1 : ℝ)) p.2
    set z0 := C0.indicator (fun _ => (1 : ℝ)) (p.1 - p.2)
    have htele : x1 * y1 * z1 - x0 * y0 * z0 =
        (x1 - x0) * y1 * z1 + x0 * (y1 - y0) * z1 + x0 * y0 * (z1 - z0) := by ring
    rw [htele]
    have ht1 : (x1 - x0) * y1 * z1 ≤ (x1 - x0) * y1 :=
      (mul_le_mul_of_nonneg_left (hind_01 C' (p.1 - p.2)).2
        (mul_nonneg (sub_nonneg.mpr (hind_le hsubA' p.1)) (hind_01 B' p.2).1)).trans_eq (mul_one _)
    have ht2 : x0 * (y1 - y0) * z1 ≤ x1 * (y1 - y0) := by
      have h1 : x0 * (y1 - y0) * z1 ≤ x0 * (y1 - y0) :=
        (mul_le_mul_of_nonneg_left (hind_01 C' (p.1 - p.2)).2
          (mul_nonneg (hind_01 A0 p.1).1 (sub_nonneg.mpr (hind_le hsubB' p.2)))).trans_eq (mul_one _)
      exact h1.trans (mul_le_mul_of_nonneg_right (hind_le hsubA' p.1) (sub_nonneg.mpr (hind_le hsubB' p.2)))
    have ht3 : x0 * y0 * (z1 - z0) ≤ x1 * (z1 - z0) := by
      have h1 : x0 * y0 ≤ x1 := (mul_le_mul_of_nonneg_left (hind_01 B0 p.2).2 (hind_01 A0 p.1).1).trans_eq (mul_one _) |>.trans (hind_le hsubA' p.1)
      exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (hind_le hsubC' (p.1 - p.2)))
    linarith
  -- Combine all 5 steps and bound the error `< 10 * M0 * ε ≤ δ`!
  have herr1 : (volume (A \ KA)).toReal * (volume B).toReal ≤ ε * (volume B).toReal :=
    mul_le_mul_of_nonneg_right hKAd.le ENNReal.toReal_nonneg
  have herr2 : (volume A).toReal * (volume (B \ KB)).toReal ≤ (volume A).toReal * ε :=
    mul_le_mul_of_nonneg_left hKBd.le ENNReal.toReal_nonneg
  have herr3 : (volume A).toReal * (volume (C \ KC)).toReal ≤ (volume A).toReal * ε :=
    mul_le_mul_of_nonneg_left hKCd.le ENNReal.toReal_nonneg
  have h10 : ε * (volume B).toReal + (volume A).toReal * ε + (volume A).toReal * ε +
      (ε * (2 * b + ε) + (2 * a + ε) * ε + (2 * a + ε) * ε) ≤ 10 * M0 * ε := by
    have h2a : 2 * a = (volume A).toReal := by dsimp only [a]; ring
    have h2b : 2 * b = (volume B).toReal := by dsimp only [b]; ring
    rw [h2a, h2b]
    have hεM : ε ≤ M0 := by dsimp only [M0]; linarith [ENNReal.toReal_nonneg (a := volume A), ENNReal.toReal_nonneg (a := volume B), ENNReal.toReal_nonneg (a := volume C)]
    nlinarith [ENNReal.toReal_nonneg (a := volume A), ENNReal.toReal_nonneg (a := volume B), ENNReal.toReal_nonneg (a := volume C)]
  have h10δ : 10 * M0 * ε ≤ δ := by
    have := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ 10 * M0 by positivity)
    rwa [mul_div_cancel₀ _ (show 10 * M0 ≠ 0 by positivity)] at this
  linarith

/-! ## Part 2: 1D Symmetric Decreasing Rearrangement and Function Riesz Inequality -/

/-- 1D symmetric decreasing rearrangement `f^*(x) = sup { t ≥ 0 | vol({f > t}) > 2|x| }`.
For bounded compactly supported nonnegative `f`, `f^*` is even, nonincreasing in `|x|`,
equimeasurable with `f`, and satisfies the 1D Riesz rearrangement inequality. -/
noncomputable def symmRearr1D (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup { t : ℝ | 0 ≤ t ∧ 2 * |x| < (volume { y : ℝ | t < f y }).toReal }

lemma symmRearr1D_even (f : ℝ → ℝ) (x : ℝ) : symmRearr1D f (-x) = symmRearr1D f x := by
  unfold symmRearr1D; simp

lemma symmRearr1D_anti (f : ℝ → ℝ) {x y : ℝ} (hxy : |x| ≤ |y|)
    (hbdd : ∃ M : ℝ, ∀ z, f z ≤ M) :
    symmRearr1D f y ≤ symmRearr1D f x := by
  unfold symmRearr1D
  by_cases hne : { t : ℝ | 0 ≤ t ∧ 2 * |y| < (volume { z : ℝ | t < f z }).toReal }.Nonempty
  · refine csSup_le_csSup ?_ hne fun t ht => ⟨ht.1, lt_of_le_of_lt (by linarith) ht.2⟩
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨max M 0, fun t ht => ?_⟩
    by_contra hgt; push Not at hgt
    have hempty : { z : ℝ | t < f z } = ∅ := by
      ext z; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hM z).trans (le_trans (le_max_left M 0) hgt.le)
    have ht2 : 2 * |x| < (volume { z : ℝ | t < f z }).toReal := ht.2
    rw [hempty, measure_empty, ENNReal.toReal_zero] at ht2
    linarith [abs_nonneg x]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.sSup_nonneg (s := { t : ℝ | 0 ≤ t ∧ 2 * |x| < (volume { z : ℝ | t < f z }).toReal }) (fun t ht => ht.1)

lemma symmRearr1D_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ symmRearr1D f x :=
  Real.sSup_nonneg fun t ht => ht.1

lemma symmRearr1D_le_bound {f : ℝ → ℝ} {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ z, f z ≤ M) (x : ℝ) :
    symmRearr1D f x ≤ M := by
  unfold symmRearr1D
  refine Real.sSup_le (fun t ht => ?_) hM_nn
  by_contra hgt; push Not at hgt
  have hempty : { z : ℝ | t < f z } = ∅ := by
    ext z; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (hM z).trans hgt.le
  have ht2 : 2 * |x| < (volume { z : ℝ | t < f z }).toReal := ht.2
  rw [hempty, measure_empty, ENNReal.toReal_zero] at ht2
  linarith [abs_nonneg x]

/-- Superlevel set characterization: for `t ≥ 0` and bounded `f` supported in `[-R, R]`,
`t < symmRearr1D f x ↔ 2 * |x| < vol({f > t})` (modulo the endpoints `2|x| = vol({f > t})`). -/
lemma symmRearr1D_gt_iff_of_supp {f : ℝ → ℝ} {M R : ℝ} (hM_nn : 0 ≤ M) (hR_nn : 0 ≤ R)
    (hM : ∀ z, f z ≤ M) (hsupp : ∀ z, R < |z| → f z = 0) {t x : ℝ} (ht : 0 ≤ t) :
    (t < symmRearr1D f x → 2 * |x| ≤ (volume { y : ℝ | t < f y }).toReal) ∧
    (2 * |x| < (volume { y : ℝ | t < f y }).toReal → t ≤ symmRearr1D f x) := by
  have hsub_R : ∀ s : ℝ, 0 ≤ s → { y : ℝ | s < f y } ⊆ Icc (-R) R := fun s hs y hy => by
    by_contra hnot
    have hgt : R < |y| := lt_of_not_ge fun h => hnot (abs_le.mp h)
    have hy' : s < f y := hy
    rw [hsupp y hgt] at hy'; linarith
  have hfin : ∀ s : ℝ, 0 ≤ s → volume { y : ℝ | s < f y } < ⊤ := fun s hs =>
    lt_of_le_of_lt (measure_mono (hsub_R s hs)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  constructor
  · intro hlt
    by_contra hgt; push Not at hgt
    -- Every `s` in the set has `s < t`, so `sSup ≤ t`!
    have hle : symmRearr1D f x ≤ t := by
      unfold symmRearr1D
      refine Real.sSup_le (fun s hs => ?_) ht
      by_contra hst; push Not at hst
      have hmono : (volume { y : ℝ | s < f y }).toReal ≤ (volume { y : ℝ | t < f y }).toReal :=
        ENNReal.toReal_mono (hfin t ht).ne (measure_mono fun y hy => lt_trans hst hy)
      linarith [hs.2]
    linarith
  · intro hlt
    unfold symmRearr1D
    refine le_csSup ?_ ⟨ht, hlt⟩
    refine ⟨M, fun s hs => ?_⟩
    by_contra hgt; push Not at hgt
    have hempty : { y : ℝ | s < f y } = ∅ := by
      ext y; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hM y).trans hgt.le
    have hs2 : 2 * |x| < (volume { y : ℝ | s < f y }).toReal := hs.2
    rw [hempty, measure_empty, ENNReal.toReal_zero] at hs2
    linarith [abs_nonneg x]

/-- `symmRearr1D f` is supported in `[-R, R]` whenever `f` is supported in `[-R, R]`. -/
lemma symmRearr1D_supp {f : ℝ → ℝ} {M R : ℝ} (hM_nn : 0 ≤ M) (hR_nn : 0 ≤ R)
    (hM : ∀ z, f z ≤ M) (hsupp : ∀ z, R < |z| → f z = 0) {x : ℝ} (hx : R < |x|) :
    symmRearr1D f x = 0 := by
  refine le_antisymm ?_ (symmRearr1D_nonneg f x)
  by_contra hpos; push Not at hpos
  have hle := (symmRearr1D_gt_iff_of_supp hM_nn hR_nn hM hsupp le_rfl).1 hpos
  have hsub : { y : ℝ | 0 < f y } ⊆ Icc (-R) R := fun y hy => by
    by_contra hnot
    have hgt : R < |y| := lt_of_not_ge fun h => hnot (abs_le.mp h)
    have hy' : 0 < f y := hy
    rw [hsupp y hgt] at hy'; linarith
  have hvol : (volume { y : ℝ | 0 < f y }).toReal ≤ 2 * R := by
    have h1 := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
    linarith
  linarith

/-- Measurability of `symmRearr1D f` (it is antitone in `|x|`). -/
lemma measurable_symmRearr1D {f : ℝ → ℝ} (hbdd : ∃ M : ℝ, ∀ z, f z ≤ M) :
    Measurable (symmRearr1D f) := by
  let φ : ℝ → ℝ := fun r => if r < 0 then symmRearr1D f 0 else symmRearr1D f r
  have hanti : Antitone φ := fun r₁ r₂ h12 => by
    dsimp only [φ]
    by_cases h2 : r₂ < 0 <;> by_cases h1 : r₁ < 0 <;> simp only [h1, h2, ↓reduceIte]
    · exact le_rfl
    · linarith
    · exact symmRearr1D_anti f (by rw [abs_zero]; exact abs_nonneg _) hbdd
    · exact symmRearr1D_anti f (by rw [abs_of_nonneg (not_lt.mp h1), abs_of_nonneg (not_lt.mp h2)]; exact h12) hbdd
  have heq : symmRearr1D f = φ ∘ abs := by
    funext x; dsimp only [Function.comp_apply, φ]
    rw [if_neg (not_lt.mpr (abs_nonneg x))]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, symmRearr1D_even]
  rw [heq]; exact hanti.measurable.comp continuous_abs.measurable

/-- Vertical-shift stability of `symmRearr1D`: if `0 ≤ f, g` are bounded, `g` has finite-measure
positive superlevel sets, and `f ≤ g + c` (`c ≥ 0`), then `symmRearr1D f x ≤ symmRearr1D g x + c`. -/
lemma symmRearr1D_le_add {f g : ℝ → ℝ} {M c : ℝ} (hM_nn : 0 ≤ M) (hc : 0 ≤ c)
    (hMg : ∀ z, g z ≤ M) (hg_fin : ∀ s > 0, volume { y : ℝ | s < g y } < ⊤)
    (hle : ∀ z, f z ≤ g z + c) (x : ℝ) :
    symmRearr1D f x ≤ symmRearr1D g x + c := by
  unfold symmRearr1D
  refine Real.sSup_le (fun t ht => ?_) (add_nonneg (Real.sSup_nonneg fun s hs => hs.1) hc)
  by_cases htc : t ≤ c
  · linarith [Real.sSup_nonneg (s := { s : ℝ | 0 ≤ s ∧ 2 * |x| < (volume { y : ℝ | s < g y }).toReal }) fun s hs => hs.1]
  · push Not at htc
    have hsub : { y : ℝ | t < f y } ⊆ { y : ℝ | t - c < g y } := fun y hy => by
      have hy' : t < f y := hy; have := hle y; show t - c < g y; linarith
    have hvol_lt : 2 * |x| < (volume { y : ℝ | t - c < g y }).toReal :=
      lt_of_lt_of_le ht.2 (ENNReal.toReal_mono (hg_fin (t - c) (by linarith)).ne (measure_mono hsub))
    have hle_sSup : t - c ≤ sSup { s : ℝ | 0 ≤ s ∧ 2 * |x| < (volume { y : ℝ | s < g y }).toReal } := by
      refine le_csSup ?_ ⟨by linarith, hvol_lt⟩
      refine ⟨M, fun s hs => ?_⟩
      by_contra hgt; push Not at hgt
      have hempty : { y : ℝ | s < g y } = ∅ := by
        ext y; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hMg y).trans hgt.le
      have hs2 : 2 * |x| < (volume { y : ℝ | s < g y }).toReal := hs.2
      rw [hempty, measure_empty, ENNReal.toReal_zero] at hs2
      linarith [abs_nonneg x]
    linarith

/-- Equimeasurability of `symmRearr1D f` and `f`: for every `t > 0`,
`volume { x | t < symmRearr1D f x } = volume { x | t < f x }`. -/
lemma volume_superlevel_symmRearr1D {f : ℝ → ℝ} {M R : ℝ} (hM_nn : 0 ≤ M) (hR_nn : 0 ≤ R)
    (hM : ∀ z, f z ≤ M) (hsupp : ∀ z, R < |z| → f z = 0) {t : ℝ} (ht : 0 < t) :
    (volume { x : ℝ | t < symmRearr1D f x }).toReal = (volume { x : ℝ | t < f x }).toReal := by
  set a := (volume { y : ℝ | t < f y }).toReal / 2
  have ha_nn : 0 ≤ a := by positivity
  have hsub1 : Ioo (-a) a ⊆ { x : ℝ | t < symmRearr1D f x } := fun x hx => by
    -- Wait: `2|x| < 2a = vol({f > t})` only gives `t ≤ f^*(x)`; to get strict `t < f^*(x)` we use
    -- right-continuity of `s ↦ vol({f > s})`!
    have hlt : 2 * |x| < (volume { y : ℝ | t < f y }).toReal := by
      have habs : |x| < a := abs_lt.mpr hx
      dsimp only [a] at habs; linarith
    -- By upward continuity of measure along `t + 1/(n+1) ↓ t`, `⋃ n, {f > t + 1/(n+1)} = {f > t}`!
    have hunion : (⋃ n : ℕ, { y : ℝ | t + 1 / ((n : ℝ) + 1) < f y }) = { y : ℝ | t < f y } := by
      ext y; simp only [mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
        exact ⟨n, by linarith⟩
    have hmono : Monotone (fun n : ℕ => { y : ℝ | t + 1 / ((n : ℝ) + 1) < f y }) := fun m n hmn y hy => by
      have hy' : t + 1 / ((m : ℝ) + 1) < f y := hy
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      show t + 1 / ((n : ℝ) + 1) < f y; linarith
    have hfin : volume { y : ℝ | t < f y } < ⊤ := by
      have hsubR : { y : ℝ | t < f y } ⊆ Icc (-R) R := fun y hy => by
        by_contra hnot
        have hgt : R < |y| := lt_of_not_ge fun h => hnot (abs_le.mp h)
        have hy' : t < f y := hy
        rw [hsupp y hgt] at hy'; linarith
      exact lt_of_le_of_lt (measure_mono hsubR) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have htend : Tendsto (fun n : ℕ => (volume { y : ℝ | t + 1 / ((n : ℝ) + 1) < f y }).toReal) atTop
        (𝓝 (volume { y : ℝ | t < f y }).toReal) := by
      have h1 : Tendsto (fun n : ℕ => volume { y : ℝ | t + 1 / ((n : ℝ) + 1) < f y }) atTop
          (𝓝 (volume { y : ℝ | t < f y })) := by
        rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
      exact (ENNReal.continuousAt_toReal hfin.ne).tendsto.comp h1
    obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hlt)).exists
    have hle := (symmRearr1D_gt_iff_of_supp hM_nn hR_nn hM hsupp (by positivity : 0 ≤ t + 1 / ((n : ℝ) + 1))).2 hn
    show t < symmRearr1D f x; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hsub2 : { x : ℝ | t < symmRearr1D f x } ⊆ Icc (-a) a := fun x hx => by
    have hle := (symmRearr1D_gt_iff_of_supp hM_nn hR_nn hM hsupp ht.le).1 hx
    have habs : |x| ≤ a := by dsimp only [a]; linarith
    exact abs_le.mp habs
  have hvol1 : (volume (Ioo (-a) a)).toReal = 2 * a := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have hvol2 : (volume (Icc (-a) a)).toReal = 2 * a := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hle1 : 2 * a ≤ (volume { x : ℝ | t < symmRearr1D f x }).toReal := by
    rw [← hvol1]
    exact ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono hsub2) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
      (measure_mono hsub1)
  have hle2 : (volume { x : ℝ | t < symmRearr1D f x }).toReal ≤ 2 * a := by
    rw [← hvol2]
    exact ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub2)
  have h2a : 2 * a = (volume { y : ℝ | t < f y }).toReal := by dsimp only [a]; ring
  linarith

/-- Staircase equimeasurability: for any `p > 0` and bounded compactly supported nonnegative
measurable `f : ℝ → ℝ`, `∫ (symmRearr1D f x)^p = ∫ (f x)^p`. -/
lemma symmRearr1D_integral_rpow {f : ℝ → ℝ} {M R p : ℝ} (hM_nn : 0 ≤ M) (hR_nn : 0 ≤ R) (hp : 0 < p)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    (hM : ∀ z, f z ≤ M) (hsupp : ∀ z, R < |z| → f z = 0) :
    (∫ x : ℝ, (symmRearr1D f x) ^ p) = ∫ x : ℝ, (f x) ^ p := by
  -- Both integrals equal `∫ x in Icc (-R) R, ...` and are approximated within `ε` by the same
  -- Riemann staircase `∑_{k=1}^N ((k/N M)^p - ((k-1)/N M)^p) * vol({f > (k-1)/N M})`?
  -- Even simpler: approximate `u(x)^p` on `Icc (-R) R` by `u_N(x) = ∑_{k=1}^N (M^p / N) * 1_{u(x)^p > k M^p / N}`!
  -- Since `u(x)^p > s ↔ u(x) > s^(1/p)` for `s > 0`, `vol({(f^*)^p > s}) = vol({f^p > s})`!
  have hvol_pow : ∀ s : ℝ, 0 < s →
      (volume { x : ℝ | s < (symmRearr1D f x) ^ p }).toReal = (volume { x : ℝ | s < (f x) ^ p }).toReal := by
    intro s hs
    have heq1 : { x : ℝ | s < (symmRearr1D f x) ^ p } = { x : ℝ | s ^ (1 / p) < symmRearr1D f x } := by
      ext x; simp only [mem_setOf_eq]
      constructor
      · intro h
        have := Real.rpow_lt_rpow hs.le h (show 0 < 1 / p by positivity)
        rwa [← Real.rpow_mul (symmRearr1D_nonneg f x), mul_one_div_cancel hp.ne', Real.rpow_one] at this
      · intro h
        have := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hs _).le h hp
        rwa [← Real.rpow_mul hs.le, one_div_mul_cancel hp.ne', Real.rpow_one] at this
    have heq2 : { x : ℝ | s < (f x) ^ p } = { x : ℝ | s ^ (1 / p) < f x } := by
      ext x; simp only [mem_setOf_eq]
      constructor
      · intro h
        have := Real.rpow_lt_rpow hs.le h (show 0 < 1 / p by positivity)
        rwa [← Real.rpow_mul (hf_nn x), mul_one_div_cancel hp.ne', Real.rpow_one] at this
      · intro h
        have := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hs _).le h hp
        rwa [← Real.rpow_mul hs.le, one_div_mul_cancel hp.ne', Real.rpow_one] at this
    rw [heq1, heq2]
    exact volume_superlevel_symmRearr1D hM_nn hR_nn hM hsupp (Real.rpow_pos_of_pos hs _)
  -- For any bounded nonnegative measurable `u` supported on `Icc (-R) R` with `u ≤ B`,
  -- `|∫ u - (B / N) * ∑_{k ∈ Finset.Icc 1 N} vol({u > k B / N})| ≤ (B / N) * (2 R)`!
  have hstair : ∀ (u : ℝ → ℝ) (B : ℝ) (N : ℕ), 0 ≤ B → 1 ≤ N →
      (∀ x, 0 ≤ u x) → (∀ x, u x ≤ B) → Measurable u → (∀ x, R < |x| → u x = 0) →
      |(∫ x : ℝ, u x) - (B / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (volume { x : ℝ | (k : ℝ) * (B / (N : ℝ)) < u x }).toReal| ≤
        (B / (N : ℝ)) * (2 * R) := by
    intro u B N hB hN hu_nn hu_le hu_meas hu_supp
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let step : ℝ → ℝ := fun x => (B / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
      ({ y : ℝ | (k : ℝ) * (B / (N : ℝ)) < u y }).indicator (fun _ => (1 : ℝ)) x
    have hsub_R : ∀ k ∈ Finset.Icc 1 N, { y : ℝ | (k : ℝ) * (B / (N : ℝ)) < u y } ⊆ Icc (-R) R := by
      intro k hk y hy
      by_contra hnot
      have hgt : R < |y| := lt_of_not_ge fun h => hnot (abs_le.mp h)
      have hy' : (k : ℝ) * (B / (N : ℝ)) < u y := hy
      rw [hu_supp y hgt] at hy'
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (B / (N : ℝ)) := by positivity
      linarith
    have hint_ind : ∀ k ∈ Finset.Icc 1 N,
        Integrable (({ y : ℝ | (k : ℝ) * (B / (N : ℝ)) < u y }).indicator (fun _ => (1 : ℝ))) volume := by
      intro k hk
      have hfin : volume { y : ℝ | (k : ℝ) * (B / (N : ℝ)) < u y } < ⊤ :=
        lt_of_le_of_lt (measure_mono (hsub_R k hk)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      exact (integrableOn_const (C := (1 : ℝ)) (s := { y : ℝ | (k : ℝ) * (B / (N : ℝ)) < u y })
        (hs := hfin.ne)).integrable_indicator (measurableSet_lt measurable_const hu_meas)
    have hstep_int : Integrable step volume :=
      (integrable_finsetSum _ hint_ind).const_mul _
    have hstep_val : (∫ x : ℝ, step x) =
        (B / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (volume { x : ℝ | (k : ℝ) * (B / (N : ℝ)) < u x }).toReal := by
      dsimp only [step]
      rw [integral_const_mul, integral_finsetSum _ hint_ind]
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_indicator (measurableSet_lt measurable_const hu_meas), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hu_int : Integrable u volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc |>.const_mul B).mono'
        hu_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn x)]
      by_cases hx : x ∈ Icc (-R) R
      · simp [hx, hu_le x]
      · have hgt : R < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
        simp [hx, hu_supp x hgt]
    -- Pointwise: `0 ≤ u x - step x ≤ (B / N) * 1_{Icc (-R) R}(x)`!
    have hpt_le : ∀ x : ℝ, 0 ≤ u x - step x ∧ u x - step x ≤ (B / (N : ℝ)) * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ Icc (-R) R
      · rw [Set.indicator_of_mem hx, mul_one]
        by_cases hB0 : B = 0
        · subst hB0
          have hu0 : u x = 0 := le_antisymm (hu_le x) (hu_nn x)
          simp [step, hu0]
        · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
          set δ := B / (N : ℝ)
          have hδ_pos : 0 < δ := by positivity
          -- Count how many `k ∈ {1..N}` satisfy `k * δ < u x`!
          set F : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ => (k : ℝ) * δ < u x
          set m := F.card
          have hsum_eq : (∑ k ∈ Finset.Icc 1 N, ({ y : ℝ | (k : ℝ) * δ < u y }).indicator (fun _ => (1 : ℝ)) x) = (m : ℝ) := by
            rw [Finset.sum_indicator_eq_sum_filter]
            simp [m, F]
          have hstep_x : step x = δ * (m : ℝ) := by dsimp only [step, δ]; rw [hsum_eq]
          rw [hstep_x]
          have hfilter_eq : F = Finset.Icc 1 m := by
            have hdown : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ∈ F → a ∈ F := by
              intro a b ha hab hb
              rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
              refine ⟨⟨ha, hab.trans hb.1.2⟩, lt_of_le_of_lt ?_ hb.2⟩
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hδ_pos.le
            have hsub_m : ∀ k ∈ F, k ≤ m := by
              intro k hk
              have hsub : Finset.Icc 1 k ⊆ F := fun j hj =>
                hdown j k (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hk
              have hc := Finset.card_le_card hsub
              rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
            have hsub1 : F ⊆ Finset.Icc 1 m := fun k hk =>
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, hsub_m k hk⟩
            exact Finset.eq_of_subset_of_card_le hsub1 (by rw [Nat.card_Icc, Nat.add_sub_cancel])
          constructor
          · rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
            · rw [hm0, Nat.cast_zero, mul_zero, sub_zero]; exact hu_nn x
            · have hm_in : m ∈ F := by rw [hfilter_eq, Finset.mem_Icc]; exact ⟨hm_pos, le_rfl⟩
              have hlt := (Finset.mem_filter.mp hm_in).2
              linarith
          · by_cases hmN : m < N
            · have hnot : m + 1 ∉ F := by rw [hfilter_eq, Finset.mem_Icc]; omega
              rw [Finset.mem_filter, Finset.mem_Icc] at hnot
              push Not at hnot
              have hle := hnot ⟨by omega, by omega⟩
              push_cast at hle; linarith
            · have hm_ge : N ≤ m := not_lt.mp hmN
              have hm_le : m ≤ N := by
                have := Finset.card_le_card (Finset.filter_subset (fun k : ℕ => (k : ℝ) * δ < u x) (Finset.Icc 1 N))
                rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
              have hm_eq : m = N := le_antisymm hm_le hm_ge
              rw [hm_eq]; dsimp only [δ]
              rw [div_mul_cancel₀ _ hN_pos.ne']
              linarith [hu_le x]
      · have hgt : R < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
        have hu0 : u x = 0 := hu_supp x hgt
        have hstep0 : step x = 0 := by
          dsimp only [step]
          have hzero : ∀ k ∈ Finset.Icc 1 N, ({ y : ℝ | (k : ℝ) * (B / (N : ℝ)) < u y }).indicator (fun _ => (1 : ℝ)) x = 0 := by
            intro k hk; apply Set.indicator_of_notMem; simp only [mem_setOf_eq, hu0, not_lt]; positivity
          rw [Finset.sum_eq_zero hzero, mul_zero]
        rw [Set.indicator_of_notMem hx, hu0, hstep0]; simp
    rw [← hstep_val, ← integral_sub hu_int hstep_int]
    have hnn : 0 ≤ ∫ x : ℝ, (u x - step x) := integral_nonneg fun x => (hpt_le x).1
    rw [abs_of_nonneg hnn]
    calc (∫ x : ℝ, (u x - step x))
        ≤ ∫ x : ℝ, (B / (N : ℝ)) * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) x :=
          integral_mono (hu_int.sub hstep_int)
            (((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
              (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).const_mul _)
            fun x => (hpt_le x).2
      _ = (B / (N : ℝ)) * (2 * R) := by
          rw [integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  -- Apply `hstair` to `(symmRearr1D f)^p` and `f^p`, whose staircase sums are IDENTICAL by `hvol_pow`!
  refine le_antisymm ?_ ?_ <;>
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M ^ p * (2 * R) + 1) / ε)
    have hN1 : 1 ≤ N := by
      have : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
      exact Nat.cast_pos.mp this
    have h1 := hstair (fun x => (symmRearr1D f x) ^ p) (M ^ p) N (Real.rpow_nonneg hM_nn p) hN1
      (fun x => Real.rpow_nonneg (symmRearr1D_nonneg f x) p)
      (fun x => Real.rpow_le_rpow (symmRearr1D_nonneg f x) (symmRearr1D_le_bound hM_nn hM x) hp.le)
      ((Real.continuous_rpow_const hp.le).measurable.comp (measurable_symmRearr1D ⟨M, hM⟩))
      (fun x hx => by rw [symmRearr1D_supp hM_nn hR_nn hM hsupp hx, Real.zero_rpow hp.ne'])
    have h2 := hstair (fun x => (f x) ^ p) (M ^ p) N (Real.rpow_nonneg hM_nn p) hN1
      (fun x => Real.rpow_nonneg (hf_nn x) p)
      (fun x => Real.rpow_le_rpow (hf_nn x) (hM x) hp.le)
      ((Real.continuous_rpow_const hp.le).measurable.comp hf_meas)
      (fun x hx => by rw [hsupp x hx, Real.zero_rpow hp.ne'])
    have hsum_eq : ∑ k ∈ Finset.Icc 1 N, (volume { x : ℝ | (k : ℝ) * (M ^ p / (N : ℝ)) < (symmRearr1D f x) ^ p }).toReal =
        ∑ k ∈ Finset.Icc 1 N, (volume { x : ℝ | (k : ℝ) * (M ^ p / (N : ℝ)) < (f x) ^ p }).toReal := by
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hM0 : M = 0
      · subst hM0
        have h1z : ∀ x, symmRearr1D f x = 0 := fun x => le_antisymm (symmRearr1D_le_bound le_rfl hM x) (symmRearr1D_nonneg f x)
        have h2z : ∀ x, f x = 0 := fun x => le_antisymm (hM x) (hf_nn x)
        simp [h1z, h2z, Real.zero_rpow hp.ne']
      · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
        have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
        exact hvol_pow _ (by positivity)
    rw [hsum_eq] at h1
    have herr : 2 * ((M ^ p / (N : ℝ)) * (2 * R)) < ε := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hmul := (div_lt_iff₀ hε).mp hN
      rw [show 2 * (M ^ p / (N : ℝ) * (2 * R)) = 2 * (M ^ p * (2 * R)) / (N : ℝ) by ring, div_lt_iff₀ hN_pos]
      linarith
    linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2]

/-- **1D Riesz Rearrangement for Bounded Compactly Supported Nonnegative Measurable Functions (`riesz_1d_bdd_supp`):**
`∫ u, ∫ v, f u * g v * h (u - v) ≤ ∫ u, ∫ v, (symmRearr1D f u) * (symmRearr1D g v) * (symmRearr1D h (u - v))`. -/
theorem riesz_1d_bdd_supp {f g h : ℝ → ℝ} {M R : ℝ} (hM_pos : 0 < M) (hR_pos : 0 < R)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x)
    (hf_m : Measurable f) (hg_m : Measurable g) (hh_m : Measurable h)
    (hf_le : ∀ x, f x ≤ M) (hg_le : ∀ x, g x ≤ M) (hh_le : ∀ x, h x ≤ M)
    (hf_supp : ∀ x, R < |x| → f x = 0) (hg_supp : ∀ x, R < |x| → g x = 0) (hh_supp : ∀ x, R < |x| → h x = 0) :
    (∫ u : ℝ, ∫ v : ℝ, f u * g v * h (u - v)) ≤
      ∫ u : ℝ, ∫ v : ℝ, symmRearr1D f u * symmRearr1D g v * symmRearr1D h (u - v) := by
  -- Staircase approximation: for every `N ≥ 1`, let
  -- `u_N(x) = (M / N) * ∑_{k=1}^N 1_{u(x) > k M / N}` and `u*_N(x) = (M / N) * ∑_{k=1}^N 1_{[-a_k, a_k]}(x)`
  -- where `2 a_k = vol({u > k M / N})`.
  -- By `riesz_1d_sets` + finite trilinearity, `∫∫ f_N g_N h_N ≤ ∫∫ f*_N g*_N h*_N`!
  -- And `u_N ≤ u ≤ u_N + (M/N) 1_{[-R, R]}` AND `u*_N ≤ symmRearr1D u` (up to null endpoints)!
  -- Letting `N → ∞` yields the inequality!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Choose `N` large enough that `3 * (M/N) * M^2 * (2R)^2 < ε`!
  obtain ⟨N, hN⟩ := exists_nat_gt (12 * M ^ 3 * R ^ 2 / ε + 1)
  have hN1 : 1 ≤ N := by
    have hpos : (1 : ℝ) ≤ (N : ℝ) := by linarith [show (0 : ℝ) ≤ 12 * M ^ 3 * R ^ 2 / ε by positivity]
    exact_mod_cast hpos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set δ := M / (N : ℝ)
  have hδ_pos : 0 < δ := by positivity
  -- Helper: staircase function `stair u` and its symmetrized version `stairSymm u`!
  let stair : (ℝ → ℝ) → ℝ → ℝ := fun u x =>
    δ * ∑ k ∈ Finset.Icc 1 N, ({ y : ℝ | (k : ℝ) * δ < u y }).indicator (fun _ => (1 : ℝ)) x
  let stairSymm : (ℝ → ℝ) → ℝ → ℝ := fun u x =>
    δ * ∑ k ∈ Finset.Icc 1 N,
      (Icc (-((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2))
        ((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) x
  have hsub_R : ∀ (u : ℝ → ℝ), (∀ x, R < |x| → u x = 0) → ∀ k ∈ Finset.Icc 1 N,
      { y : ℝ | (k : ℝ) * δ < u y } ⊆ Icc (-R) R := fun u hu k hk y hy => by
    by_contra hnot
    have hgt : R < |y| := lt_of_not_ge fun h => hnot (abs_le.mp h)
    have hy' : (k : ℝ) * δ < u y := hy
    rw [hu y hgt] at hy'; linarith [show 0 ≤ (k : ℝ) * δ by positivity]
  have hfin_u : ∀ (u : ℝ → ℝ), (∀ x, R < |x| → u x = 0) → ∀ k ∈ Finset.Icc 1 N,
      volume { y : ℝ | (k : ℝ) * δ < u y } < ⊤ := fun u hu k hk =>
    lt_of_le_of_lt (measure_mono (hsub_R u hu k hk)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  -- Key properties of `stair u` and `stairSymm u`:
  -- 1. `0 ≤ stair u x ≤ u x` and `u x - stair u x ≤ δ * 1_{[-R, R]}(x)`!
  have hstair_bounds : ∀ (u : ℝ → ℝ), (∀ x, 0 ≤ u x) → (∀ x, u x ≤ M) → (∀ x, R < |x| → u x = 0) →
      ∀ x : ℝ, 0 ≤ stair u x ∧ stair u x ≤ u x ∧ u x ≤ stair u x + δ * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) x := by
    intro u hu_nn hu_le hu_supp x
    have hnn : 0 ≤ stair u x := mul_nonneg hδ_pos.le (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    by_cases hx : x ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hx, mul_one]
      set F : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ => (k : ℝ) * δ < u x
      set m := F.card
      have hsum_eq : (∑ k ∈ Finset.Icc 1 N, ({ y : ℝ | (k : ℝ) * δ < u y }).indicator (fun _ => (1 : ℝ)) x) = (m : ℝ) := by
        rw [Finset.sum_indicator_eq_sum_filter]; simp [m, F]
      have hst : stair u x = δ * (m : ℝ) := by dsimp only [stair]; rw [hsum_eq]
      have hfilter_eq : F = Finset.Icc 1 m := by
        have hdown : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ∈ F → a ∈ F := by
          intro a b ha hab hb
          rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
          refine ⟨⟨ha, hab.trans hb.1.2⟩, lt_of_le_of_lt ?_ hb.2⟩
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hδ_pos.le
        have hsub_m : ∀ k ∈ F, k ≤ m := by
          intro k hk
          have hc := Finset.card_le_card (show Finset.Icc 1 k ⊆ F from fun j hj =>
            hdown j k (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hk)
          rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
        exact Finset.eq_of_subset_of_card_le (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, hsub_m k hk⟩)
          (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      refine ⟨hnn, ?_, ?_⟩
      · rw [hst]
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · rw [hm0, Nat.cast_zero, mul_zero]; exact hu_nn x
        · have hm_in : m ∈ F := by rw [hfilter_eq, Finset.mem_Icc]; exact ⟨hm_pos, le_rfl⟩
          linarith [(Finset.mem_filter.mp hm_in).2]
      · rw [hst]
        by_cases hmN : m < N
        · have hnot : m + 1 ∉ F := by rw [hfilter_eq, Finset.mem_Icc]; omega
          rw [Finset.mem_filter, Finset.mem_Icc] at hnot; push Not at hnot
          have hle := hnot ⟨by omega, by omega⟩; push_cast at hle; linarith
        · have hm_le : m ≤ N := by
            have := Finset.card_le_card (Finset.filter_subset (fun k : ℕ => (k : ℝ) * δ < u x) (Finset.Icc 1 N))
            rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
          have hm_eq : m = N := le_antisymm hm_le (not_lt.mp hmN)
          rw [hm_eq]; dsimp only [δ]; rw [div_mul_cancel₀ _ hN_pos.ne']; linarith [hu_le x]
    · have hgt : R < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
      have hu0 : u x = 0 := hu_supp x hgt
      have hst0 : stair u x = 0 := by
        dsimp only [stair]
        have hzero : ∀ k ∈ Finset.Icc 1 N, ({ y : ℝ | (k : ℝ) * δ < u y }).indicator (fun _ => (1 : ℝ)) x = 0 := by
          intro k _
          apply Set.indicator_of_notMem
          intro hmem; have h1 : (k : ℝ) * δ < u x := hmem; rw [hu0] at h1; linarith [show (0 : ℝ) ≤ (k : ℝ) * δ by positivity]
        rw [Finset.sum_eq_zero hzero, mul_zero]
      rw [Set.indicator_of_notMem hx, hu0, hst0]; simp
  -- 2. `stairSymm u x ≤ symmRearr1D u x` for a.e. `x` (in fact whenever `|x|` avoids the `N` endpoints `a_k`)!
  have hstairSymm_le_ae : ∀ (u : ℝ → ℝ), (∀ x, u x ≤ M) → (∀ x, R < |x| → u x = 0) →
      ∀ᵐ x : ℝ ∂volume, stairSymm u x ≤ symmRearr1D u x := by
    intro u hu_le hu_supp
    have hbad : ∀ k ∈ Finset.Icc 1 N,
        ∀ᵐ x : ℝ ∂volume, |x| ≠ (volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2 := fun k _ => by
      set a := (volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2
      have hsub : { x : ℝ | |x| = a } ⊆ ({a, -a} : Set ℝ) := fun x hx => by
        rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl <;> simp
      rw [ae_iff]
      have hnull : volume ({a, -a} : Set ℝ) = 0 := Set.Finite.measure_zero (Set.toFinite _) volume
      exact measure_mono_null (fun x hx => hsub (not_not.mp hx)) hnull
    have hall : ∀ᵐ x : ℝ ∂volume, ∀ k ∈ Finset.Icc 1 N, |x| ≠ (volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2 :=
      (ae_ball_iff (Finset.countable_toSet (Finset.Icc 1 N))).mpr hbad
    filter_upwards [hall] with x hx
    -- Let `m` be the largest `k ∈ {1..N}` with `|x| < a_k`; then `stairSymm u x = m * δ ≤ symmRearr1D u x`!
    set F : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ => x ∈ Icc (-((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2))
      ((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2)
    have hsum_eq : (∑ k ∈ Finset.Icc 1 N,
        (Icc (-((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2))
          ((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) x) = (F.card : ℝ) := by
      rw [Finset.sum_indicator_eq_sum_filter]; simp [F]
    dsimp only [stairSymm]; rw [hsum_eq]
    rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero]; exact symmRearr1D_nonneg u x
    · -- `F` is downward-closed in `Icc 1 N` since `k ↦ vol({u > k δ})` is antitone!
      have hdown : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ∈ F → a ∈ F := by
        intro a b ha hab hb
        rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
        refine ⟨⟨ha, hab.trans hb.1.2⟩, ?_⟩
        have hvol_le : (volume { y : ℝ | (b : ℝ) * δ < u y }).toReal ≤ (volume { y : ℝ | (a : ℝ) * δ < u y }).toReal :=
          ENNReal.toReal_mono (hfin_u u hu_supp a (Finset.mem_Icc.mpr ⟨ha, hab.trans hb.1.2⟩)).ne
            (measure_mono fun y hy => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hδ_pos.le) hy)
        exact ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
      have hsub_m : ∀ k ∈ F, k ≤ F.card := fun k hk => by
        have hc := Finset.card_le_card (show Finset.Icc 1 k ⊆ F from fun j hj =>
          hdown j k (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hk)
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
      set m := F.card
      have hF_eq : F = Finset.Icc 1 m :=
        Finset.eq_of_subset_of_card_le (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, hsub_m k hk⟩)
          (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      have hm_in : m ∈ F := hF_eq.symm ▸ Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩
      have hm_icc := (Finset.mem_filter.mp hm_in).1
      have hmem := (Finset.mem_filter.mp hm_in).2
      have hne := hx m hm_icc
      have hlt : 2 * |x| < (volume { y : ℝ | (m : ℝ) * δ < u y }).toReal := by
        have hle : |x| ≤ (volume { y : ℝ | (m : ℝ) * δ < u y }).toReal / 2 := abs_le.mpr hmem
        have hlt' : |x| < (volume { y : ℝ | (m : ℝ) * δ < u y }).toReal / 2 := lt_of_le_of_ne hle hne
        linarith
      have hge := (symmRearr1D_gt_iff_of_supp hM_pos.le hR_pos.le hu_le hu_supp (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)).2 hlt
      linarith
  -- Step 1: `∫∫ f g h - ∫∫ (stair f) (stair g) (stair h) ≤ 3 * δ * M^2 * (2 R)^2 < ε`!
  have hint_prod_bdd : ∀ (u v w : ℝ → ℝ), Measurable u → Measurable v → Measurable w →
      (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) → (∀ x, 0 ≤ w x) →
      (∀ x, u x ≤ M) → (∀ x, v x ≤ M) → (∀ x, w x ≤ M) →
      (∀ x, R < |x| → u x = 0) → (∀ x, R < |x| → v x = 0) →
      Integrable (fun p : ℝ × ℝ => u p.1 * v p.2 * w (p.1 - p.2)) (volume.prod volume) := by
    intro u v w hum hvm hwm hun hvn hwn hul hvl hwl hus hvs
    have hbase := (((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mul_prod
      ((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc)).const_mul (M ^ 3)
    refine hbase.mono' ((hum.comp measurable_fst |>.mul (hvm.comp measurable_snd) |>.mul (hwm.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hun _) (hvn _)) (hwn _))]
    by_cases hp1 : p.1 ∈ Icc (-R) R
    · by_cases hp2 : p.2 ∈ Icc (-R) R
      · simp only [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2, mul_one]
        have h12 : u p.1 * v p.2 ≤ M * M := mul_le_mul (hul _) (hvl _) (hvn _) hM_pos.le
        have h123 : u p.1 * v p.2 * w (p.1 - p.2) ≤ M * M * M := mul_le_mul h12 (hwl _) (hwn _) (by positivity)
        linarith [show M ^ 3 = M * M * M by ring]
      · have hgt : R < |p.2| := lt_of_not_ge fun h => hp2 (abs_le.mp h)
        simp [hp2, hvs p.2 hgt]
    · have hgt : R < |p.1| := lt_of_not_ge fun h => hp1 (abs_le.mp h)
      simp [hp1, hus p.1 hgt]
  have hstair_meas : ∀ (u : ℝ → ℝ), Measurable u → Measurable (stair u) := fun u hu => by
    dsimp only [stair]
    exact measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 N) fun k _ => measurable_const.indicator (measurableSet_lt measurable_const hu))
  have hstairSymm_meas : ∀ (u : ℝ → ℝ), Measurable (stairSymm u) := fun u => by
    dsimp only [stairSymm]
    exact measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 N) fun k _ => measurable_const.indicator measurableSet_Icc)
  have hstair_supp : ∀ (u : ℝ → ℝ), (∀ x, 0 ≤ u x) → (∀ x, u x ≤ M) → (∀ x, R < |x| → u x = 0) →
      ∀ x, R < |x| → stair u x = 0 := fun u hun hul hus x hx => by
    have h1 := (hstair_bounds u hun hul hus x).1
    have h2 := (hstair_bounds u hun hul hus x).2.1
    rw [hus x hx] at h2; linarith
  have hstair_leM : ∀ (u : ℝ → ℝ), (∀ x, 0 ≤ u x) → (∀ x, u x ≤ M) → (∀ x, R < |x| → u x = 0) →
      ∀ x, stair u x ≤ M := fun u hun hul hus x => (hstair_bounds u hun hul hus x).2.1.trans (hul x)
  have hstep1 : (∫ u : ℝ, ∫ v : ℝ, f u * g v * h (u - v)) -
      (∫ u : ℝ, ∫ v : ℝ, stair f u * stair g v * stair h (u - v)) ≤ 3 * δ * M ^ 2 * (2 * R) ^ 2 := by
    have hI1 := hint_prod_bdd f g h hf_m hg_m hh_m hf_nn hg_nn hh_nn hf_le hg_le hh_le hf_supp hg_supp
    have hI2 := hint_prod_bdd (stair f) (stair g) (stair h) (hstair_meas f hf_m) (hstair_meas g hg_m) (hstair_meas h hh_m)
      (fun x => (hstair_bounds f hf_nn hf_le hf_supp x).1) (fun x => (hstair_bounds g hg_nn hg_le hg_supp x).1)
      (fun x => (hstair_bounds h hh_nn hh_le hh_supp x).1)
      (hstair_leM f hf_nn hf_le hf_supp) (hstair_leM g hg_nn hg_le hg_supp) (hstair_leM h hh_nn hh_le hh_supp)
      (hstair_supp f hf_nn hf_le hf_supp) (hstair_supp g hg_nn hg_le hg_supp)
    rw [← MeasureTheory.integral_prod _ hI1, ← MeasureTheory.integral_prod _ hI2, ← integral_sub hI1 hI2]
    have hdom := (((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mul_prod
      ((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc)).const_mul (3 * δ * M ^ 2)
    have hdom_val : (∫ p : ℝ × ℝ, (3 * δ * M ^ 2) *
        ((Icc (-R) R).indicator (fun _ => (1 : ℝ)) p.1 * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) p.2) ∂(volume.prod volume)) =
        3 * δ * M ^ 2 * (2 * R) ^ 2 := by
      rw [integral_const_mul, MeasureTheory.integral_prod_mul, integral_indicator measurableSet_Icc,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [← hdom_val]
    refine integral_mono (hI1.sub hI2) hdom fun p => ?_
    have hfB := hstair_bounds f hf_nn hf_le hf_supp p.1
    have hgB := hstair_bounds g hg_nn hg_le hg_supp p.2
    have hhB := hstair_bounds h hh_nn hh_le hh_supp (p.1 - p.2)
    by_cases hp1 : p.1 ∈ Icc (-R) R
    · by_cases hp2 : p.2 ∈ Icc (-R) R
      · simp only [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2, mul_one]
        have hdf : f p.1 - stair f p.1 ≤ δ := by simpa [hp1] using sub_le_iff_le_add'.mpr hfB.2.2
        have hdg : g p.2 - stair g p.2 ≤ δ := by simpa [hp2] using sub_le_iff_le_add'.mpr hgB.2.2
        have hdh : h (p.1 - p.2) - stair h (p.1 - p.2) ≤ δ := by
          have h1 : (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (p.1 - p.2) ≤ 1 := by
            by_cases hc : p.1 - p.2 ∈ Icc (-R) R <;> simp [hc]
          nlinarith [hhB.2.2]
        have htele : f p.1 * g p.2 * h (p.1 - p.2) - stair f p.1 * stair g p.2 * stair h (p.1 - p.2) =
            (f p.1 - stair f p.1) * g p.2 * h (p.1 - p.2) +
            stair f p.1 * (g p.2 - stair g p.2) * h (p.1 - p.2) +
            stair f p.1 * stair g p.2 * (h (p.1 - p.2) - stair h (p.1 - p.2)) := by ring
        rw [htele]
        have ht1 : (f p.1 - stair f p.1) * g p.2 * h (p.1 - p.2) ≤ δ * M ^ 2 := by
          have := mul_le_mul (mul_le_mul hdf (hg_le p.2) (hg_nn p.2) hδ_pos.le) (hh_le (p.1 - p.2)) (hh_nn _) (by positivity)
          linarith [show δ * M * M = δ * M ^ 2 by ring]
        have ht2 : stair f p.1 * (g p.2 - stair g p.2) * h (p.1 - p.2) ≤ δ * M ^ 2 := by
          have := mul_le_mul (mul_le_mul (hfB.2.1.trans (hf_le p.1)) hdg (sub_nonneg.mpr hgB.2.1) hM_pos.le) (hh_le (p.1 - p.2)) (hh_nn _) (by positivity)
          linarith [show M * δ * M = δ * M ^ 2 by ring]
        have ht3 : stair f p.1 * stair g p.2 * (h (p.1 - p.2) - stair h (p.1 - p.2)) ≤ δ * M ^ 2 := by
          have := mul_le_mul (mul_le_mul (hfB.2.1.trans (hf_le p.1)) (hgB.2.1.trans (hg_le p.2)) hgB.1 hM_pos.le) hdh (sub_nonneg.mpr hhB.2.1) (by positivity)
          linarith [show M * M * δ = δ * M ^ 2 by ring]
        linarith
      · have hgt : R < |p.2| := lt_of_not_ge fun h => hp2 (abs_le.mp h)
        simp [hp2, hg_supp p.2 hgt, hstair_supp g hg_nn hg_le hg_supp p.2 hgt]
    · have hgt : R < |p.1| := lt_of_not_ge fun h => hp1 (abs_le.mp h)
      simp [hp1, hf_supp p.1 hgt, hstair_supp f hf_nn hf_le hf_supp p.1 hgt]
  -- Step 2: `∫∫ (stair f) (stair g) (stair h) ≤ ∫∫ (stairSymm f) (stairSymm g) (stairSymm h)` by `riesz_1d_sets`!
  have hstep2 : (∫ u : ℝ, ∫ v : ℝ, stair f u * stair g v * stair h (u - v)) ≤
      ∫ u : ℝ, ∫ v : ℝ, stairSymm f u * stairSymm g v * stairSymm h (u - v) := by
    -- Expand both sides as `δ^3 * ∑_{i, j, k ∈ Icc 1 N} tripleSet ...`!
    have hexp_L : (∫ u : ℝ, ∫ v : ℝ, stair f u * stair g v * stair h (u - v)) =
        δ ^ 3 * ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          tripleSet { y | (i : ℝ) * δ < f y } { y | (j : ℝ) * δ < g y } { y | (k : ℝ) * δ < h y } := by
      have hI := hint_prod_bdd (stair f) (stair g) (stair h) (hstair_meas f hf_m) (hstair_meas g hg_m) (hstair_meas h hh_m)
        (fun x => (hstair_bounds f hf_nn hf_le hf_supp x).1) (fun x => (hstair_bounds g hg_nn hg_le hg_supp x).1)
        (fun x => (hstair_bounds h hh_nn hh_le hh_supp x).1)
        (hstair_leM f hf_nn hf_le hf_supp) (hstair_leM g hg_nn hg_le hg_supp) (hstair_leM h hh_nn hh_le hh_supp)
        (hstair_supp f hf_nn hf_le hf_supp) (hstair_supp g hg_nn hg_le hg_supp)
      rw [← MeasureTheory.integral_prod _ hI]
      have hpt : ∀ p : ℝ × ℝ, stair f p.1 * stair g p.2 * stair h (p.1 - p.2) =
          δ ^ 3 * ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            ({ y | (i : ℝ) * δ < f y }).indicator (fun _ => (1 : ℝ)) p.1 *
            ({ y | (j : ℝ) * δ < g y }).indicator (fun _ => (1 : ℝ)) p.2 *
            ({ y | (k : ℝ) * δ < h y }).indicator (fun _ => (1 : ℝ)) (p.1 - p.2) := fun p => by
        dsimp only [stair]
        have hpull : (δ * ∑ i ∈ Finset.Icc 1 N, ({ y | (i : ℝ) * δ < f y }).indicator (fun _ => (1 : ℝ)) p.1) *
            (δ * ∑ j ∈ Finset.Icc 1 N, ({ y | (j : ℝ) * δ < g y }).indicator (fun _ => (1 : ℝ)) p.2) *
            (δ * ∑ k ∈ Finset.Icc 1 N, ({ y | (k : ℝ) * δ < h y }).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) =
            δ ^ 3 * ((∑ i ∈ Finset.Icc 1 N, ({ y | (i : ℝ) * δ < f y }).indicator (fun _ => (1 : ℝ)) p.1) *
              (∑ j ∈ Finset.Icc 1 N, ({ y | (j : ℝ) * δ < g y }).indicator (fun _ => (1 : ℝ)) p.2) *
              (∑ k ∈ Finset.Icc 1 N, ({ y | (k : ℝ) * δ < h y }).indicator (fun _ => (1 : ℝ)) (p.1 - p.2))) := by ring
        rw [hpull]; congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      have hint_ijk : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
          Integrable (fun p : ℝ × ℝ =>
            ({ y | (i : ℝ) * δ < f y }).indicator (fun _ => (1 : ℝ)) p.1 *
            ({ y | (j : ℝ) * δ < g y }).indicator (fun _ => (1 : ℝ)) p.2 *
            ({ y | (k : ℝ) * δ < h y }).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) (volume.prod volume) := fun i hi j hj k hk => by
        have hbase := ((integrableOn_const (C := (1 : ℝ)) (s := { y | (i : ℝ) * δ < f y }) (hs := (hfin_u f hf_supp i hi).ne)).integrable_indicator
          (measurableSet_lt measurable_const hf_m)).mul_prod
          ((integrableOn_const (C := (1 : ℝ)) (s := { y | (j : ℝ) * δ < g y }) (hs := (hfin_u g hg_supp j hj).ne)).integrable_indicator
            (measurableSet_lt measurable_const hg_m))
        refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
        · exact (((measurable_const.indicator (measurableSet_lt measurable_const hf_m)).comp measurable_fst).mul
            ((measurable_const.indicator (measurableSet_lt measurable_const hg_m)).comp measurable_snd) |>.mul
            ((measurable_const.indicator (measurableSet_lt measurable_const hh_m)).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1),
            abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2)]
          exact (mul_le_mul_of_nonneg_left (by by_cases hc : p.1 - p.2 ∈ { y | (k : ℝ) * δ < h y } <;> simp [hc])
            (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2))).trans_eq (mul_one _)
      rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hint_ijk i hi j hj k hk]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hint_ijk i hi j hj k hk]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_finsetSum _ fun k hk => hint_ijk i hi j hj k hk]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [MeasureTheory.integral_prod _ (hint_ijk i hi j hj k hk)]; rfl
    have hss_supp : ∀ (u : ℝ → ℝ), (∀ x, R < |x| → u x = 0) → ∀ x, R < |x| → stairSymm u x = 0 := fun u hu x hx => by
      dsimp only [stairSymm]
      rw [Finset.sum_eq_zero fun k hk => ?_, mul_zero]
      apply Set.indicator_of_notMem
      intro hmem
      have hvol : (volume { y : ℝ | (k : ℝ) * δ < u y }).toReal ≤ 2 * R := by
        have h1 := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono (hsub_R u hu k hk))
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1; linarith
      have habs : |x| ≤ (volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2 := abs_le.mpr hmem
      linarith
    have hss_leM : ∀ (u : ℝ → ℝ) (x : ℝ), stairSymm u x ≤ M := fun u x => by
      dsimp only [stairSymm]
      have hsum : (∑ k ∈ Finset.Icc 1 N, (Icc (-((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2))
          ((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) x) ≤ (N : ℝ) := by
        calc _ ≤ ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
                by_cases h : x ∈ Icc (-((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2))
                  ((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2) <;> simp [h]
          _ = (N : ℝ) := by simp
      calc δ * _ ≤ δ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum hδ_pos.le
        _ = M := by dsimp only [δ]; exact div_mul_cancel₀ M hN_pos.ne'
    have hss_nn : ∀ (u : ℝ → ℝ) (x : ℝ), 0 ≤ stairSymm u x := fun u x =>
      mul_nonneg hδ_pos.le (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    have hexp_R : (∫ u : ℝ, ∫ v : ℝ, stairSymm f u * stairSymm g v * stairSymm h (u - v)) =
        δ ^ 3 * ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          tripleInterval 0 ((volume { y | (i : ℝ) * δ < f y }).toReal / 2)
            0 ((volume { y | (j : ℝ) * δ < g y }).toReal / 2)
            0 ((volume { y | (k : ℝ) * δ < h y }).toReal / 2) := by
      have hI := hint_prod_bdd (stairSymm f) (stairSymm g) (stairSymm h)
        (hstairSymm_meas f) (hstairSymm_meas g) (hstairSymm_meas h)
        (hss_nn f) (hss_nn g) (hss_nn h) (hss_leM f) (hss_leM g) (hss_leM h)
        (hss_supp f hf_supp) (hss_supp g hg_supp)
      rw [← MeasureTheory.integral_prod _ hI]
      have hpt : ∀ p : ℝ × ℝ, stairSymm f p.1 * stairSymm g p.2 * stairSymm h (p.1 - p.2) =
          δ ^ 3 * ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            (Icc (-((volume { y | (i : ℝ) * δ < f y }).toReal / 2)) ((volume { y | (i : ℝ) * δ < f y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) p.1 *
            (Icc (-((volume { y | (j : ℝ) * δ < g y }).toReal / 2)) ((volume { y | (j : ℝ) * δ < g y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) p.2 *
            (Icc (-((volume { y | (k : ℝ) * δ < h y }).toReal / 2)) ((volume { y | (k : ℝ) * δ < h y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2) := fun p => by
        dsimp only [stairSymm]
        have hpull : (δ * ∑ i ∈ Finset.Icc 1 N, (Icc (-((volume { y | (i : ℝ) * δ < f y }).toReal / 2)) ((volume { y | (i : ℝ) * δ < f y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) p.1) *
            (δ * ∑ j ∈ Finset.Icc 1 N, (Icc (-((volume { y | (j : ℝ) * δ < g y }).toReal / 2)) ((volume { y | (j : ℝ) * δ < g y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) p.2) *
            (δ * ∑ k ∈ Finset.Icc 1 N, (Icc (-((volume { y | (k : ℝ) * δ < h y }).toReal / 2)) ((volume { y | (k : ℝ) * δ < h y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) =
            δ ^ 3 * ((∑ i ∈ Finset.Icc 1 N, (Icc (-((volume { y | (i : ℝ) * δ < f y }).toReal / 2)) ((volume { y | (i : ℝ) * δ < f y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) p.1) *
              (∑ j ∈ Finset.Icc 1 N, (Icc (-((volume { y | (j : ℝ) * δ < g y }).toReal / 2)) ((volume { y | (j : ℝ) * δ < g y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) p.2) *
              (∑ k ∈ Finset.Icc 1 N, (Icc (-((volume { y | (k : ℝ) * δ < h y }).toReal / 2)) ((volume { y | (k : ℝ) * δ < h y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2))) := by ring
        rw [hpull]; congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      have hint_ijk : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
          Integrable (fun p : ℝ × ℝ =>
            (Icc (-((volume { y | (i : ℝ) * δ < f y }).toReal / 2)) ((volume { y | (i : ℝ) * δ < f y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) p.1 *
            (Icc (-((volume { y | (j : ℝ) * δ < g y }).toReal / 2)) ((volume { y | (j : ℝ) * δ < g y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) p.2 *
            (Icc (-((volume { y | (k : ℝ) * δ < h y }).toReal / 2)) ((volume { y | (k : ℝ) * δ < h y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2))
            (volume.prod volume) := fun i _ j _ k _ => by
        have hbase := ((integrableOn_const (C := (1 : ℝ))
          (s := Icc (-((volume { y | (i : ℝ) * δ < f y }).toReal / 2)) ((volume { y | (i : ℝ) * δ < f y }).toReal / 2))
          (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mul_prod
          ((integrableOn_const (C := (1 : ℝ))
            (s := Icc (-((volume { y | (j : ℝ) * δ < g y }).toReal / 2)) ((volume { y | (j : ℝ) * δ < g y }).toReal / 2))
            (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc)
        refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
        · exact (((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
            ((measurable_const.indicator measurableSet_Icc).comp measurable_snd) |>.mul
            ((measurable_const.indicator measurableSet_Icc).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1),
            abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2)]
          exact (mul_le_mul_of_nonneg_left (by by_cases hc : p.1 - p.2 ∈ Icc (-((volume { y | (k : ℝ) * δ < h y }).toReal / 2)) ((volume { y | (k : ℝ) * δ < h y }).toReal / 2) <;> simp [hc])
            (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.2))).trans_eq (mul_one _)
      rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hint_ijk i hi j hj k hk]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hint_ijk i hi j hj k hk]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_finsetSum _ fun k hk => hint_ijk i hi j hj k hk]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [MeasureTheory.integral_prod _ (hint_ijk i hi j hj k hk)]
      unfold tripleInterval; simp only [zero_sub, zero_add]
    rw [hexp_L, hexp_R]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_) (by positivity)
    exact riesz_1d_sets (measurableSet_lt measurable_const hf_m) (measurableSet_lt measurable_const hg_m)
      (measurableSet_lt measurable_const hh_m) (hfin_u f hf_supp i hi) (hfin_u g hg_supp j hj) (hfin_u h hh_supp k hk)
  -- Step 3: `∫∫ (stairSymm f) (stairSymm g) (stairSymm h) ≤ ∫∫ f* g* h*` by `hstairSymm_le_ae`!
  have hstep3 : (∫ u : ℝ, ∫ v : ℝ, stairSymm f u * stairSymm g v * stairSymm h (u - v)) ≤
      ∫ u : ℝ, ∫ v : ℝ, symmRearr1D f u * symmRearr1D g v * symmRearr1D h (u - v) := by
    have hss_supp : ∀ (u : ℝ → ℝ), (∀ x, R < |x| → u x = 0) → ∀ x, R < |x| → stairSymm u x = 0 := fun u hu x hx => by
      dsimp only [stairSymm]
      rw [Finset.sum_eq_zero fun k hk => ?_, mul_zero]
      apply Set.indicator_of_notMem; intro hmem
      have hvol : (volume { y : ℝ | (k : ℝ) * δ < u y }).toReal ≤ 2 * R := by
        have h1 := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono (hsub_R u hu k hk))
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1; linarith
      linarith [abs_le.mpr hmem]
    have hss_leM : ∀ (u : ℝ → ℝ) (x : ℝ), stairSymm u x ≤ M := fun u x => by
      dsimp only [stairSymm]
      have hsum : (∑ k ∈ Finset.Icc 1 N, (Icc (-((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2))
          ((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2)).indicator (fun _ => (1 : ℝ)) x) ≤ (N : ℝ) := by
        calc _ ≤ ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
                by_cases h : x ∈ Icc (-((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2))
                  ((volume { y : ℝ | (k : ℝ) * δ < u y }).toReal / 2) <;> simp [h]
          _ = (N : ℝ) := by simp
      calc δ * _ ≤ δ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum hδ_pos.le
        _ = M := by dsimp only [δ]; exact div_mul_cancel₀ M hN_pos.ne'
    have hss_nn : ∀ (u : ℝ → ℝ) (x : ℝ), 0 ≤ stairSymm u x := fun u x =>
      mul_nonneg hδ_pos.le (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    have hI1 := hint_prod_bdd (stairSymm f) (stairSymm g) (stairSymm h)
      (hstairSymm_meas f) (hstairSymm_meas g) (hstairSymm_meas h)
      (hss_nn f) (hss_nn g) (hss_nn h) (hss_leM f) (hss_leM g) (hss_leM h)
      (hss_supp f hf_supp) (hss_supp g hg_supp)
    have hI2 := hint_prod_bdd (symmRearr1D f) (symmRearr1D g) (symmRearr1D h)
      (measurable_symmRearr1D ⟨M, hf_le⟩) (measurable_symmRearr1D ⟨M, hg_le⟩) (measurable_symmRearr1D ⟨M, hh_le⟩)
      (symmRearr1D_nonneg f) (symmRearr1D_nonneg g) (symmRearr1D_nonneg h)
      (symmRearr1D_le_bound hM_pos.le hf_le) (symmRearr1D_le_bound hM_pos.le hg_le) (symmRearr1D_le_bound hM_pos.le hh_le)
      (fun x hx => symmRearr1D_supp hM_pos.le hR_pos.le hf_le hf_supp hx)
      (fun x hx => symmRearr1D_supp hM_pos.le hR_pos.le hg_le hg_supp hx)
    rw [← MeasureTheory.integral_prod _ hI1, ← MeasureTheory.integral_prod _ hI2]
    refine integral_mono_ae hI1 hI2 ?_
    have ha1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae_eq_comp
      (show (fun x => max (stairSymm f x - symmRearr1D f x) 0) =ᵐ[volume] 0 from by
        filter_upwards [hstairSymm_le_ae f hf_le hf_supp] with x hx; simp [max_eq_right (sub_nonpos.mpr hx)])
    have ha2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae_eq_comp
      (show (fun x => max (stairSymm g x - symmRearr1D g x) 0) =ᵐ[volume] 0 from by
        filter_upwards [hstairSymm_le_ae g hg_le hg_supp] with x hx; simp [max_eq_right (sub_nonpos.mpr hx)])
    have hqmp_sub : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 - p.2) (volume.prod volume) volume := by
      have hsh : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) := by
        have hm_sh : Measurable (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) := (measurable_fst.sub measurable_snd).prodMk measurable_snd
        refine ⟨hm_sh, (Measure.prod_eq fun U V hU hV => ?_).symm⟩
        rw [Measure.map_apply hm_sh (hU.prod hV)]
        have hpre : (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) ⁻¹' (U ×ˢ V) = { p | p.2 ∈ V ∧ p.1 - p.2 ∈ U } := by ext p; simp [and_comm]
        rw [hpre, Measure.prod_apply_symm (hpre ▸ (hU.prod hV).preimage hm_sh)]
        have hind : (fun v : ℝ => volume { u : ℝ | v ∈ V ∧ u - v ∈ U }) = V.indicator (fun _ => volume U) := by
          funext v; by_cases hv : v ∈ V
          · rw [Set.indicator_of_mem hv]
            have : { u : ℝ | v ∈ V ∧ u - v ∈ U } = (fun u => u - v) ⁻¹' U := by ext u; simp [hv]
            rw [this]; exact (measurePreserving_sub_right (volume : Measure ℝ) v).measure_preimage hU.nullMeasurableSet
          · rw [Set.indicator_of_notMem hv]
            have : { u : ℝ | v ∈ V ∧ u - v ∈ U } = ∅ := by ext u; simp [hv]
            rw [this, measure_empty]
        change (∫⁻ v : ℝ, volume { u : ℝ | v ∈ V ∧ u - v ∈ U } ∂volume) = volume U * volume V
        rw [hind, lintegral_indicator hV, setLIntegral_const, mul_comm]
      exact (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp hsh.quasiMeasurePreserving
    have ha3 : (fun p : ℝ × ℝ => max (stairSymm h (p.1 - p.2) - symmRearr1D h (p.1 - p.2)) 0) =ᵐ[volume.prod volume] 0 :=
      Measure.QuasiMeasurePreserving.ae_eq_comp hqmp_sub
        (show (fun x => max (stairSymm h x - symmRearr1D h x) 0) =ᵐ[volume] 0 from by
          filter_upwards [hstairSymm_le_ae h hh_le hh_supp] with x hx; simp [max_eq_right (sub_nonpos.mpr hx)])
    filter_upwards [ha1, ha2, ha3] with p hp1 hp2 hp3
    have hle1 : stairSymm f p.1 ≤ symmRearr1D f p.1 := by
      have : max (stairSymm f p.1 - symmRearr1D f p.1) 0 = 0 := hp1
      linarith [le_max_left (stairSymm f p.1 - symmRearr1D f p.1) 0]
    have hle2 : stairSymm g p.2 ≤ symmRearr1D g p.2 := by
      have : max (stairSymm g p.2 - symmRearr1D g p.2) 0 = 0 := hp2
      linarith [le_max_left (stairSymm g p.2 - symmRearr1D g p.2) 0]
    have hle3 : stairSymm h (p.1 - p.2) ≤ symmRearr1D h (p.1 - p.2) := by
      have : max (stairSymm h (p.1 - p.2) - symmRearr1D h (p.1 - p.2)) 0 = 0 := hp3
      linarith [le_max_left (stairSymm h (p.1 - p.2) - symmRearr1D h (p.1 - p.2)) 0]
    exact mul_le_mul (mul_le_mul hle1 hle2 (hss_nn g p.2) (symmRearr1D_nonneg f p.1))
      hle3 (hss_nn h (p.1 - p.2)) (mul_nonneg (symmRearr1D_nonneg f p.1) (symmRearr1D_nonneg g p.2))
  have herr : 3 * δ * M ^ 2 * (2 * R) ^ 2 < ε := by
    have h1 : 12 * M ^ 3 * R ^ 2 / ε < (N : ℝ) := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    dsimp only [δ]
    rw [show 3 * (M / (N : ℝ)) * M ^ 2 * (2 * R) ^ 2 = 12 * M ^ 3 * R ^ 2 / (N : ℝ) by ring, div_lt_iff₀ hN_pos]
    linarith
  linarith

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
