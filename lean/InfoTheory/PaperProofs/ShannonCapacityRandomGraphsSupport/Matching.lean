import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Exclusion
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.CliquePart
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Pigeonhole

/-!
# Independent matchings in the strong square have size `O(log n)`
-/

open scoped BigOperators
open Filter InfoTheory

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

/-- Independence of a set of two-letter words, written as pairs. -/
def PairIndep {V : Type*} (G : SimpleGraph V) (E : Finset (V × V)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Compat G x.1 y.1 → ¬ Compat G x.2 y.2

lemma PairIndep.mono {V : Type*} {G : SimpleGraph V} {E E' : Finset (V × V)} (h : PairIndep G E)
    (hE : E' ⊆ E) : PairIndep G E' := fun x hx y hy => h x (hE hx) y (hE hy)

/-- No independent array of `⌈12 log₂ n⌉` words with pairwise disjoint letter sets. -/
def MatchEvent (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ U : Fin ⌈12 * lg n⌉₊ → Fin 2 → Fin n, (∀ i j, i ≠ j → ∀ s t, U i s ≠ U j t) →
    ¬ IndepArray G U

lemma deltaJ_eq_zero {n m k : ℕ} {p : ℝ} {U : Fin m → Fin k → Fin n}
    (hU : ∀ i j, i ≠ j → ∀ s t, U i s ≠ U j t) : deltaJ p U = 0 := by
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have ha' : a.1 < a.2 := by simpa [rowPairs] using ha
  have hb' : b.1 < b.2 := by simpa [rowPairs] using hb
  rw [ind_false, zero_mul]
  rintro ⟨hab, hov⟩
  obtain ⟨e, he⟩ := Finset.card_pos.1 hov
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 he
  obtain ⟨s, -, hs⟩ := mem_query.1 h1
  obtain ⟨t, -, ht⟩ := mem_query.1 h2
  have hrow : ∀ i j s t, U i s = U j t → i = j := fun i j s t h => by
    by_contra hij; exact hU i j hij s t h
  rcases Sym2.eq_iff.1 (hs.trans ht.symm) with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hab (Prod.ext (hrow _ _ _ _ h3) (hrow _ _ _ _ h4))
  · have h5 := hrow _ _ _ _ h3
    have h6 := hrow _ _ _ _ h4
    rw [h5, h6] at ha'
    exact lt_asymm ha' hb'

theorem match_whp : Whp half (fun n G => MatchEvent n G) := by
  have hlim : Tendsto (fun n : ℕ => Real.exp (-lg n)) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_lg
  refine whp_of_le _ hlim ?_
  filter_upwards [tendsto_lg.eventually_ge_atTop 3, eventually_ge_atTop 2] with n hL hn
  classical
  set m := ⌈12 * lg n⌉₊ with hm
  have hm1 : 12 * lg n ≤ m := Nat.le_ceil _
  have h1 : GP (Fin n) half (fun G => ¬ MatchEvent n G) ≤ GP (Fin n) half (fun G =>
      ∃ U ∈ (Finset.univ : Finset (Fin m → Fin 2 → Fin n)),
        (∀ i j, i ≠ j → ∀ s t, U i s ≠ U j t) ∧ IndepArray G U) := by
    refine GP_mono _ fun G hG => ?_
    unfold MatchEvent at hG
    push Not at hG
    obtain ⟨U, hU, hI⟩ := hG
    exact ⟨U, Finset.mem_univ _, hU, hI⟩
  refine h1.trans ((GP_exists_le _ _ _).trans ?_)
  have h2 : ∀ U ∈ (Finset.univ : Finset (Fin m → Fin 2 → Fin n)),
      GP (Fin n) half (fun G => (∀ i j, i ≠ j → ∀ s t, U i s ≠ U j t) ∧ IndepArray G U) ≤
        Real.exp (-(m * (m - 1) / 8)) := by
    intro U _
    by_cases hU : ∀ i j, i ≠ j → ∀ s t, U i s ≠ U j t
    · refine (GP_mono (Q' := fun G => IndepArray G U) _ fun G h => h.2).trans ?_
      have hinj : Function.Injective U := fun i j h => by
        by_contra hij; exact hU i j hij 0 0 (congrFun h 0)
      refine (janson_array half U hinj).trans (Real.exp_le_exp.2 (le_of_eq ?_))
      rw [deltaJ_eq_zero hU, muJ, Nat.cast_choose_two,
        show ((half : unitInterval) : ℝ) = 1 / 2 from rfl]
      ring
    · have : GP (Fin n) half (fun G => (∀ i j, i ≠ j → ∀ s t, U i s ≠ U j t) ∧ IndepArray G U) =
          0 := by
        rw [GP_eq]; unfold Pr
        rw [Ex_congr (f' := fun _ => 0) fun X _ => ind_false fun h => hU h.1, Ex_const]
      rw [this]; positivity
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have h3 : (((n ^ 2) ^ m : ℕ) : ℝ) = Real.exp (2 * m * (Real.log 2 * lg n)) := by
    push_cast
    calc ((n : ℝ) ^ 2) ^ m = (Real.exp (Real.log 2 * lg n) ^ 2) ^ m := by
          rw [exp_lg (by omega : 0 < n)]
      _ = Real.exp ((2 * m : ℕ) * (Real.log 2 * lg n)) := by
          rw [Real.exp_nat_mul, pow_mul]
      _ = _ := by push_cast; rfl
  rw [h3, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hlog := Real.log_two_lt_d9
  have h4 : Real.log 2 * lg n ≤ 0.6931471808 * lg n := by gcongr
  have hm0 : (36 : ℝ) ≤ m := by linarith
  have h5 : 2 * (Real.log 2 * lg n) - (m - 1) / 8 ≤ -(lg n / 36) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ m)
  have h7 : lg n ≤ m * (lg n / 36) := by nlinarith
  nlinarith

section cover
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A set of words with injective projections. -/
def IsMatching (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2

lemma matching_card_le (hG : MatchEvent n G) (hL : 0 < lg n) {E : Finset (Fin n × Fin n)}
    (hE : PairIndep G E) (hm : IsMatching E) : (E.card : ℝ) ≤ 40 * lg n := by
  classical
  set m := ⌈12 * lg n⌉₊ with hmdef
  have hm1 : 1 ≤ m := Nat.ceil_pos.2 (by positivity)
  have hm2 : (m : ℝ) < 12 * lg n + 1 := Nat.ceil_lt_add_one (by positivity)
  let H : Fin n × Fin n → Fin n × Fin n → Prop := fun x y => x ≠ y ∧ (x.1 = y.2 ∨ x.2 = y.1)
  obtain ⟨c, hc1, hc2⟩ := exists_coloring H
    (fun x y h => ⟨h.1.symm, h.2.symm.imp Eq.symm Eq.symm⟩) 2 E (by
      intro U hU ⟨u, hu⟩
      refine ⟨u, hu, ?_⟩
      have h1 : (U.filter fun w => H u w) ⊆
          (U.filter fun w => u.1 = w.2) ∪ U.filter fun w => u.2 = w.1 := by
        intro w hw
        obtain ⟨hw, -, h⟩ := Finset.mem_filter.1 hw
        rcases h with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, h⟩)
      have h2 : (U.filter fun w => u.1 = w.2).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
        obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
        obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 hy
        by_contra hxy
        exact (hm x (hU hx) y (hU hy) hxy).2 (hx'.symm.trans hy')
      have h3 : (U.filter fun w => u.2 = w.1).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
        obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
        obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 hy
        by_contra hxy
        exact (hm x (hU hx) y (hU hy) hxy).1 (hx'.symm.trans hy')
      have := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      omega)
  have hle : E.card ≤ 3 * (m - 1) := by
    by_contra! hcon
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := E) (t := Finset.range 3) (f := c) (n := m - 1)
      (fun x hx => Finset.mem_range.2 (hc1 x hx)) (by simpa using hcon)
    obtain ⟨K, hK, hKc⟩ := Finset.exists_subset_card_eq
      (show m ≤ (E.filter fun x => c x = i).card by omega)
    let e : Fin m ≃ K := (K.equivFinOfCardEq hKc).symm
    have hKE : ∀ j, (e j).1 ∈ E ∧ c (e j).1 = i := fun j => Finset.mem_filter.1 (hK (e j).2)
    have hne : ∀ j j', j ≠ j' → (e j).1 ≠ (e j').1 := fun j j' h h' =>
      h (e.injective (Subtype.ext h'))
    refine hG (fun j => ![(e j).1.1, (e j).1.2]) ?_ ?_
    · intro j j' hj s t
      have h1 := hm _ (hKE j).1 _ (hKE j').1 (hne j j' hj)
      have h2 : ¬ H (e j).1 (e j').1 := fun h =>
        hc2 _ (hKE j).1 _ (hKE j').1 (hne j j' hj) h ((hKE j).2.trans (hKE j').2.symm)
      have h3 : (e j).1.1 ≠ (e j').1.2 := fun h => h2 ⟨hne j j' hj, Or.inl h⟩
      have h4 : (e j).1.2 ≠ (e j').1.1 := fun h => h2 ⟨hne j j' hj, Or.inr h⟩
      fin_cases s <;> fin_cases t
      · exact h1.1
      · exact h3
      · exact h4
      · exact h1.2
    · rintro j j' hj ⟨-, h⟩
      exact hE _ (hKE j).1 _ (hKE j').1 (hne j j' hj) (h 0) (h 1)
  have h1 : (E.card : ℝ) ≤ 3 * ((m : ℝ) - 1) := by
    have : (E.card : ℝ) ≤ ((3 * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hle
    rwa [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one, Nat.cast_ofNat] at this
  linarith

/-- A maximal matching gives small row and column covers. -/
lemma exists_cover (hG : MatchEvent n G) (hL : 0 < lg n) {E : Finset (Fin n × Fin n)}
    (hE : PairIndep G E) : ∃ R C : Finset (Fin n), (R.card : ℝ) ≤ 40 * lg n ∧
      (C.card : ℝ) ≤ 40 * lg n ∧ ∀ x ∈ E, x.1 ∈ R ∨ x.2 ∈ C := by
  classical
  obtain ⟨N, hN, hmax⟩ := (E.powerset.filter fun N => IsMatching N).exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, fun x hx => by simp at hx⟩⟩
  obtain ⟨hNE, hNm⟩ := Finset.mem_filter.1 hN
  have hNE' := Finset.mem_powerset.1 hNE
  have hc := matching_card_le hG hL (hE.mono hNE') hNm
  refine ⟨N.image Prod.fst, N.image Prod.snd,
    le_trans (by exact_mod_cast Finset.card_image_le) hc,
    le_trans (by exact_mod_cast Finset.card_image_le) hc, fun x hx => ?_⟩
  by_contra! hcon
  have h1 : ∀ y ∈ N, x.1 ≠ y.1 ∧ x.2 ≠ y.2 := fun y hy =>
    ⟨fun h => hcon.1 (Finset.mem_image.2 ⟨y, hy, h.symm⟩),
      fun h => hcon.2 (Finset.mem_image.2 ⟨y, hy, h.symm⟩)⟩
  have hxN : x ∉ N := fun h => (h1 x h).1 rfl
  have h2 := hmax (insert x N) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    (Finset.insert_subset hx hNE'), fun u hu0 v hv0 huv => by
      rcases Finset.mem_insert.1 hu0 with rfl | hu <;> rcases Finset.mem_insert.1 hv0 with rfl | hv
      · exact absurd rfl huv
      · exact h1 v hv
      · exact ⟨(h1 u hu).1.symm, (h1 u hu).2.symm⟩
      · exact hNm u hu v hv huv⟩)
  rw [Finset.card_insert_of_notMem hxN] at h2
  omega

end cover

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
