import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Rect

/-!
# Trimming: few wing classes violate the size trade-off
-/

open scoped BigOperators
open Filter

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

section select
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- Greedy choice of `t` sets that become disjoint after small trimmings. -/
lemma select_disjoint {Viol : Finset ι} {A : ι → Finset V} {C : Finset V} {a δ L : ℝ} {t : ℕ}
    (ha : 0 < a) (hL : 0 < L) (hδ : 0 ≤ δ) (hAC : ∀ i ∈ Viol, Disjoint (A i) C)
    (h3 : ∀ i ∈ Viol, ((A i).card : ℝ) ≤ 3 * L)
    (hmult : ∀ v ∉ C, ((Viol.filter fun i => v ∈ A i).card : ℝ) ≤ δ * L)
    (hV : a * L ≤ Viol.card) (ht : 2 * t ≤ a * L) (r : ℕ) : r ≤ t →
    ∃ J ⊆ Viol, J.card = r ∧ ∃ A' : ι → Finset V,
      (∀ i ∈ J, A' i ⊆ A i ∧ ((A i \ A' i).card : ℝ) ≤ 6 * t * δ / a * L) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A' i) (A' j) := by
  induction r with
  | zero => exact fun _ => ⟨∅, Finset.empty_subset _, rfl, fun _ => ∅, by simp, by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨J, hJ, hJc, A', hA', hdisj⟩ := ih (by omega)
    set U := J.biUnion A with hU
    have hrt : (r : ℝ) ≤ t := by exact_mod_cast (by omega : r ≤ t)
    have hUc : (U.card : ℝ) ≤ 3 * t * L := by
      have h1 : (U.card : ℝ) ≤ ∑ i ∈ J, ((A i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      refine h1.trans ((Finset.sum_le_card_nsmul _ _ _ fun i hi => h3 i (hJ hi)).trans ?_)
      rw [hJc, nsmul_eq_mul]; nlinarith
    have hUC : ∀ v ∈ U, v ∉ C := by
      intro v hv hvC
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.1 hv
      exact Finset.disjoint_left.1 (hAC i (hJ hi)) hvi hvC
    set rest := Viol \ J with hrest
    have hrc : a * L / 2 ≤ rest.card := by
      have h1 : rest.card + J.card = Viol.card := Finset.card_sdiff_add_card_eq_card hJ
      have h2 : (rest.card : ℝ) + J.card = Viol.card := by exact_mod_cast h1
      rw [hJc] at h2; linarith
    have hrpos : rest.Nonempty := by
      refine Finset.card_pos.1 ?_
      have : (0 : ℝ) < rest.card := lt_of_lt_of_le (by positivity) hrc
      exact_mod_cast this
    obtain ⟨i0, hi0, hi0c⟩ : ∃ i ∈ rest, ((U.filter fun v => v ∈ A i).card : ℝ) ≤
        6 * t * δ / a * L := by
      by_contra! hcon
      have h1 := Finset.sum_lt_sum_of_nonempty hrpos hcon
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : ∑ i ∈ rest, ((U.filter fun v => v ∈ A i).card : ℝ) =
          ∑ v ∈ U, ((rest.filter fun i => v ∈ A i).card : ℝ) := by
        simp only [Finset.card_filter]
        push_cast
        exact Finset.sum_comm
      have h4 : ∑ v ∈ U, ((rest.filter fun i => v ∈ A i).card : ℝ) ≤ 3 * t * L * (δ * L) := by
        refine (Finset.sum_le_card_nsmul _ _ (δ * L) fun v hv => ?_).trans ?_
        · refine le_trans ?_ (hmult v (hUC v hv))
          exact_mod_cast Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.sdiff_subset : Viol \ J ⊆ Viol))
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hUc (by positivity)
      have h5 : 3 * t * L * (δ * L) ≤ rest.card * (6 * t * δ / a * L) := by
        calc _ = a * L / 2 * (6 * t * δ / a * L) := by field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hrc (by positivity)
      linarith
    obtain ⟨hi0V, hi0J⟩ := Finset.mem_sdiff.1 hi0
    have hne : ∀ i ∈ J, i ≠ i0 := fun i hi h => hi0J (h ▸ hi)
    refine ⟨insert i0 J, Finset.insert_subset hi0V hJ, by
      rw [Finset.card_insert_of_notMem hi0J, hJc],
      fun i => if i = i0 then A i0 \ U else A' i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · dsimp only
        rw [ite_eq_left rfl]
        refine ⟨Finset.sdiff_subset, le_trans ?_ hi0c⟩
        refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
        refine Finset.mem_filter.2 ⟨?_, h1⟩
        by_contra h
        exact h2 (Finset.mem_sdiff.2 ⟨h1, h⟩)
      · dsimp only
        rw [ite_eq_right (hne i hi)]; exact hA' i hi
    · have hd : ∀ j ∈ J, Disjoint (A i0 \ U) (A' j) := fun j hj =>
        Finset.disjoint_left.2 fun v hv hvj => (Finset.mem_sdiff.1 hv).2
          (Finset.mem_biUnion.2 ⟨j, hj, (hA' j hj).1 hvj⟩)
      intro i hi0' j hj0' hij
      dsimp only
      rcases Finset.mem_insert.1 hi0' with rfl | hi <;>
        rcases Finset.mem_insert.1 hj0' with rfl | hj
      · exact absurd rfl hij
      · rw [ite_eq_left rfl, ite_eq_right (hne j hj)]; exact hd j hj
      · rw [ite_eq_left rfl, ite_eq_right (hne i hi)]; exact (hd i hi).symm
      · rw [ite_eq_right (hne i hi), ite_eq_right (hne j hj)]; exact hdisj i hi j hj hij

lemma card_rect_of_disjoint {X Y : Finset V} (h : Disjoint X Y) :
    (rect X Y).card = X.card * Y.card := by
  have h1 : ((X ×ˢ Y).filter fun a => a.1 ≠ a.2) = X ×ˢ Y := by
    refine Finset.filter_true_of_mem fun a ha => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 ha
    exact fun h' => Finset.disjoint_left.1 h h1 (h' ▸ h2)
  rw [rect, h1, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hab)
  obtain ⟨h3, h4⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hab')
  rcases Sym2.eq_iff.1 heq with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · exact Prod.ext h5 h6
  · dsimp only at h1 h2 h3 h4 h5 h6
    exact absurd (h5 ▸ h4) (Finset.disjoint_left.1 h h1)

lemma rect_self (X : Finset V) : rect X X = pairsIn X := by
  ext e
  induction e using Sym2.ind with
  | _ u v => rw [mem_rect, mem_pairsIn]; tauto

end select

/-- Per-class numerics for the trimming argument. -/
lemma trim_numerics {x x' y W W' c L a M θ : ℝ} (hx : x' + y = x) (hx' : 0 ≤ x') (hy0 : 0 ≤ y)
    (hyθ : y ≤ θ * L) (hxa : a * L ≤ x) (hx3 : x ≤ 3 * L) (ha : 0 < a) (hL : 0 < L)
    (hcM : c ≤ M * L) (hW : W ≤ W' + c * y) (hviol : (1 + a) * L < x / 2 + W / x)
    (hθ : (3 + M) * θ ≤ a ^ 2 / 4) (hLa : 3 ≤ a ^ 2 * L) (hM : 0 ≤ M) :
    x' * L + a ^ 2 / 4 * L ^ 2 ≤ x' * (x' - 1) / 2 + W' := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxa
  have h1 : (1 + a) * L * x < x ^ 2 / 2 + W := by
    have := mul_lt_mul_of_pos_right hviol hx0
    have h2 : (x / 2 + W / x) * x = x ^ 2 / 2 + W := by field_simp
    linarith
  have h2 : a * L * (a * L) ≤ a * L * x := mul_le_mul_of_nonneg_left hxa (by positivity)
  have h3 : c * y ≤ M * L * y := mul_le_mul_of_nonneg_right hcM hy0
  have h4 : (3 + M) * L * y ≤ (3 + M) * L * (θ * L) :=
    mul_le_mul_of_nonneg_left hyθ (by positivity)
  have h5 : (3 + M) * L * (θ * L) ≤ a ^ 2 / 4 * L ^ 2 := by nlinarith [sq_nonneg L]
  have h6 : 3 * L ≤ a ^ 2 * L * L := mul_le_mul_of_nonneg_right hLa hL.le
  have h7 : y * (x + x') ≤ y * (6 * L) := mul_le_mul_of_nonneg_left (by linarith) hy0
  have h8 : x ^ 2 = x' ^ 2 + y * (x + x') := by rw [← hx]; ring
  nlinarith

section det
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Deterministic form of the trimming lemma, on the event of Lemma 3 with density `0`. -/
theorem trim_det {n : ℕ} {G : SimpleGraph (Fin n)} {a M δ : ℝ} {t B : ℕ} (ha : 0 < a)
    (hM : 0 < M) (hδ : 0 < δ) (ht : 4 * (M + 1) < a ^ 2 * t)
    (hδt : (3 + M) * (6 * t * δ / a) ≤ a ^ 2 / 4)
    (hG : RectEvent (M + 3 * t) (t * (1 + B)) 0 n G) (hL1 : 1 ≤ lg n) (hLa : 3 ≤ a ^ 2 * lg n)
    (hLt : 2 * t ≤ a * lg n) {C : Finset (Fin n)} (hC : (C.card : ℝ) ≤ M * lg n)
    (I : Finset ι) (A : ι → Finset (Fin n)) (K : ι → Finset κ) (P D : ι → κ → Finset (Fin n))
    (hA : ∀ i ∈ I, IsIndepSet G (A i)) (hAC : ∀ i ∈ I, Disjoint (A i) C)
    (hx : ∀ i ∈ I, a * lg n ≤ (A i).card ∧ ((A i).card : ℝ) ≤ 3 * lg n)
    (hK : ∀ i ∈ I, (K i).card ≤ B) (hcov : ∀ i ∈ I, A i = (K i).biUnion (P i))
    (hPd : ∀ i ∈ I, ∀ r ∈ K i, ∀ r' ∈ K i, r ≠ r' → Disjoint (P i r) (P i r'))
    (hD : ∀ i ∈ I, ∀ r ∈ K i, D i r ⊆ C ∧ ∀ u ∈ P i r, ∀ v ∈ D i r, ¬ G.Adj u v)
    (hmult : ∀ v ∉ C, ((I.filter fun i => v ∈ A i).card : ℝ) ≤ δ * lg n) :
    ((I.filter fun i => ¬ ((A i).card / 2 + (∑ r ∈ K i, ((P i r).card : ℝ) * (D i r).card) /
      (A i).card ≤ (1 + a) * lg n)).card : ℝ) < a * lg n := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  set L := lg n with hLdef
  have hL0 : 0 < L := by linarith
  set Viol := I.filter fun i => ¬ ((A i).card / 2 + (∑ r ∈ K i, ((P i r).card : ℝ) *
    (D i r).card) / (A i).card ≤ (1 + a) * L) with hViol
  have hVI : Viol ⊆ I := Finset.filter_subset _ _
  obtain ⟨J, hJ, hJc, A', hA', hdisj⟩ := select_disjoint (t := t) ha hL0 hδ.le
    (fun i hi => hAC i (hVI hi)) (fun i hi => (hx i (hVI hi)).2)
    (fun v hv => le_trans (by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hVI)) (hmult v hv))
    hcon hLt t le_rfl
  have hJI : ∀ i ∈ J, i ∈ I := fun i hi => hVI (hJ hi)
  set S := C ∪ J.biUnion A' with hS
  have hA'C : ∀ i ∈ J, Disjoint (A' i) C := fun i hi => (hAC i (hJI i hi)).mono_left (hA' i hi).1
  have hScard : (S.card : ℝ) = C.card + ∑ i ∈ J, ((A' i).card : ℝ) := by
    rw [hS, Finset.card_union_of_disjoint, Finset.card_biUnion hdisj]
    · push_cast; rfl
    · exact (Finset.disjoint_biUnion_left _ _ _).2 (fun i hi => hA'C i hi) |>.symm
  have hSle : (S.card : ℝ) ≤ (M + 3 * t) * L := by
    rw [hScard]
    have h1 : ∑ i ∈ J, ((A' i).card : ℝ) ≤ J.card • (3 * L) :=
      Finset.sum_le_card_nsmul _ _ _ fun i hi => le_trans
        (by exact_mod_cast Finset.card_le_card (hA' i hi).1) (hx i (hJI i hi)).2
    rw [hJc, nsmul_eq_mul] at h1
    linarith
  -- the family of rectangles
  let 𝓘 : Finset (ι × Option κ) := J.biUnion fun i =>
    (insert none ((K i).image some)).image fun o => (i, o)
  have hmem𝓘 : ∀ i o, (i, o) ∈ 𝓘 ↔ i ∈ J ∧ (o = none ∨ ∃ r ∈ K i, some r = o) := by
    intro i o
    simp only [𝓘, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨j, hj, o', ho', rfl, rfl⟩; exact ⟨hj, ho'⟩
    · rintro ⟨hj, ho⟩; exact ⟨i, hj, o, ho, rfl, rfl⟩
  let X : ι × Option κ → Finset (Fin n) := fun q =>
    match q.2 with
    | none => A' q.1
    | some r => P q.1 r ∩ A' q.1
  let Y : ι × Option κ → Finset (Fin n) := fun q =>
    match q.2 with
    | none => A' q.1
    | some r => D q.1 r
  have hcard𝓘 : 𝓘.card ≤ t * (1 + B) := by
    rw [← hJc]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun i hi => Finset.card_image_le.trans ?_
    have h1 := Finset.card_insert_le (none : Option κ) ((K i).image some)
    have h2 : ((K i).image (some : κ → Option κ)).card ≤ (K i).card := Finset.card_image_le
    have h3 := hK i (hJI i hi)
    omega
  have hXA : ∀ q, X q ⊆ A' q.1 := by
    rintro ⟨i, o⟩; cases o
    · exact Finset.Subset.refl _
    · exact Finset.inter_subset_right
  have hYsub : ∀ q ∈ 𝓘, X q ⊆ S ∧ Y q ⊆ S := by
    rintro ⟨i, o⟩ hq
    obtain ⟨hi, ho⟩ := (hmem𝓘 i o).1 hq
    have hAS : A' i ⊆ S := (Finset.subset_biUnion_of_mem A' hi).trans Finset.subset_union_right
    refine ⟨(hXA _).trans hAS, ?_⟩
    rcases ho with rfl | ⟨r, hr, rfl⟩
    · exact hAS
    · exact (hD i (hJI i hi) r hr).1.trans Finset.subset_union_left
  have hnon : eIn G (𝓘.biUnion fun q => rect (X q) (Y q)) = 0 := by
    refine eIn_eq_zero fun u v huv => ?_
    obtain ⟨⟨i, o⟩, hq, huv⟩ := Finset.mem_biUnion.1 huv
    obtain ⟨hi, ho⟩ := (hmem𝓘 i o).1 hq
    obtain ⟨-, huv⟩ := mem_rect.1 huv
    rcases ho with rfl | ⟨r, hr, rfl⟩
    · have hin : ∀ u v, u ∈ A' i → v ∈ A' i → ¬ G.Adj u v := fun u v hu hv =>
        hA i (hJI i hi) u ((hA' i hi).1 hu) v ((hA' i hi).1 hv)
      rcases huv with h | h
      · exact hin u v h.1 h.2
      · exact hin u v h.2 h.1
    · have hin := (hD i (hJI i hi) r hr).2
      rcases huv with h | h
      · exact hin u (Finset.mem_inter.1 h.1).1 v h.2
      · exact fun hadj => hin v (Finset.mem_inter.1 h.1).1 u h.2 hadj.symm
  have hbound := hG.apply hSle 𝓘 hcard𝓘 X Y hYsub (by rw [hnon]; simp)
  rw [h2_zero, sub_zero, one_mul] at hbound
  -- disjointness of the rectangles
  have hpair : ∀ q ∈ 𝓘, ∀ q' ∈ 𝓘, q ≠ q' → Disjoint (rect (X q) (Y q)) (rect (X q') (Y q')) := by
    have hY : ∀ i o, (i, o) ∈ 𝓘 → ∀ r, o = some r → Y (i, o) ⊆ C := by
      rintro i o hq r rfl
      obtain ⟨hi, ho⟩ := (hmem𝓘 i (some r)).1 hq
      rcases ho with h | ⟨r', hr', h⟩
      · cases h
      · cases h; exact (hD i (hJI i hi) r hr').1
    -- orientation-free statement
    have key : ∀ i o, (i, o) ∈ 𝓘 → ∀ j o', (j, o') ∈ 𝓘 → ∀ u v, u ∈ X (i, o) → v ∈ Y (i, o) →
        ((u ∈ X (j, o') ∧ v ∈ Y (j, o')) ∨ (v ∈ X (j, o') ∧ u ∈ Y (j, o'))) → (i, o) = (j, o') := by
      intro i o hq j o' hq' u v hu hv h
      obtain ⟨hi, ho⟩ := (hmem𝓘 i o).1 hq
      obtain ⟨hj, ho'⟩ := (hmem𝓘 j o').1 hq'
      have huA := hXA (i, o) hu
      have huC : u ∉ C := Finset.disjoint_left.1 (hA'C i hi) huA
      have hsame : ∀ w, w ∈ A' i → w ∈ A' j → i = j := fun w h1 h2 => by
        by_contra hij; exact Finset.disjoint_left.1 (hdisj i hi j hj hij) h1 h2
      cases o with
      | none =>
        have hvA : v ∈ A' i := hv
        have hvC : v ∉ C := Finset.disjoint_left.1 (hA'C i hi) hvA
        cases o' with
        | none =>
          rcases h with h | h
          · rw [hsame u huA h.1]
          · rw [hsame v hvA h.1]
        | some r' =>
          rcases h with h | h
          · exact absurd (hY j _ hq' r' rfl h.2) hvC
          · exact absurd (hY j _ hq' r' rfl h.2) huC
      | some r =>
        have hvC : v ∈ C := hY i _ hq r rfl hv
        have hvj : v ∉ A' j := fun h' => Finset.disjoint_left.1 (hA'C j hj) h' hvC
        cases o' with
        | none =>
          rcases h with h | h
          · exact absurd h.2 hvj
          · exact absurd h.1 hvj
        | some r' =>
          rcases h with h | h
          · have hij := hsame u huA (hXA (j, some r') h.1)
            subst hij
            have hr : r ∈ K i := by
              rcases ho with h' | ⟨r1, hr1, h'⟩
              · cases h'
              · cases h'; exact hr1
            have hr' : r' ∈ K i := by
              rcases ho' with h' | ⟨r1, hr1, h'⟩
              · cases h'
              · cases h'; exact hr1
            by_cases hrr : r = r'
            · rw [hrr]
            · exact absurd (Finset.mem_inter.1 h.1).1 (Finset.disjoint_left.1
                (hPd i (hJI i hi) r hr r' hr' hrr) (Finset.mem_inter.1 hu).1)
          · exact absurd (hXA (j, some r') h.1) hvj
    rintro ⟨i, o⟩ hq ⟨j, o'⟩ hq' hne
    refine Finset.disjoint_left.2 fun e he he' => hne ?_
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨-, h1⟩ := mem_rect.1 he
      obtain ⟨-, h2⟩ := mem_rect.1 he'
      rcases h1 with h1 | h1
      · exact key i o hq j o' hq' u v h1.1 h1.2 h2
      · exact key i o hq j o' hq' v u h1.1 h1.2 h2.symm
  have hcardF : ((𝓘.biUnion fun q => rect (X q) (Y q)).card : ℝ) =
      ∑ i ∈ J, (((A' i).card : ℝ) * ((A' i).card - 1) / 2 +
        ∑ r ∈ K i, ((P i r ∩ A' i).card : ℝ) * (D i r).card) := by
    rw [Finset.card_biUnion hpair]
    push_cast
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
        Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      congr 1
      · change ((rect (A' i) (A' i)).card : ℝ) = _
        rw [rect_self, card_pairsIn]
      · refine Finset.sum_congr rfl fun r hr => ?_
        change ((rect (P i r ∩ A' i) (D i r)).card : ℝ) = _
        rw [card_rect_of_disjoint]
        · push_cast; rfl
        · exact ((hA'C i hi).mono_left Finset.inter_subset_right).mono_right
            (hD i (hJI i hi) r hr).1
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨i', o⟩ h1 h2
      obtain ⟨_, -, h1⟩ := Finset.mem_image.1 h1
      obtain ⟨_, -, h2⟩ := Finset.mem_image.1 h2
      exact hij ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  have hper : ∀ i ∈ J, ((A' i).card : ℝ) * L + a ^ 2 / 4 * L ^ 2 ≤
      ((A' i).card : ℝ) * ((A' i).card - 1) / 2 +
        ∑ r ∈ K i, ((P i r ∩ A' i).card : ℝ) * (D i r).card := by
    intro i hi
    have hiI := hJI i hi
    obtain ⟨hsub, hy⟩ := hA' i hi
    have hviol := (Finset.mem_filter.1 (hJ hi)).2
    push Not at hviol
    have hxy : ((A' i).card : ℝ) + (A i \ A' i).card = (A i).card := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [add_comm]; exact_mod_cast this
    refine trim_numerics (x := (A i).card) (y := (A i \ A' i).card)
      (W := ∑ r ∈ K i, ((P i r).card : ℝ) * (D i r).card) (c := C.card) (M := M)
      (θ := 6 * t * δ / a) hxy (Nat.cast_nonneg _) (Nat.cast_nonneg _) hy (hx i hiI).1 (hx i hiI).2
      ha hL0 hC ?_ hviol hδt hLa hM.le
    have h1 : ((A i \ A' i).card : ℝ) = ∑ r ∈ K i, ((P i r \ A' i).card : ℝ) := by
      have h2 : A i \ A' i = (K i).biUnion fun r => P i r \ A' i := by
        rw [hcov i hiI]
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨r, hr, hv⟩, h⟩ => ⟨r, hr, hv, h⟩, fun ⟨r, hr, hv, h⟩ => ⟨⟨r, hr, hv⟩, h⟩⟩
      rw [h2, Finset.card_biUnion fun r hr r' hr' hne =>
        (hPd i hiI r hr r' hr' hne).mono Finset.sdiff_subset Finset.sdiff_subset]
      push_cast; rfl
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    have h3 : ((P i r).card : ℝ) = (P i r ∩ A' i).card + (P i r \ A' i).card := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff (P i r) (A' i)).symm
    have h4 : ((D i r).card : ℝ) ≤ C.card := by
      exact_mod_cast Finset.card_le_card (hD i hiI r hr).1
    rw [h3, add_mul]
    have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (P i r \ A' i).card)
    linarith
  have hsum := Finset.sum_le_sum hper
  rw [← hcardF, Finset.sum_add_distrib, Finset.sum_const, hJc, nsmul_eq_mul, ← Finset.sum_mul]
    at hsum
  rw [hScard] at hbound
  have h32 : L ^ (3 / 2 : ℝ) ≤ L ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hCL : (C.card : ℝ) * L ≤ M * L * L := mul_le_mul_of_nonneg_right hC hL0.le
  have hLL : 0 < L ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right ht hLL]

/-- Existence of the constants of the trimming lemma; `δ` does not depend on the number of
pieces. -/
theorem exists_trim_const {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t : ℕ, 4 * (M + 1) < a ^ 2 * t ∧
      (3 + M) * (6 * t * δ / a) ≤ a ^ 2 / 4 := by
  obtain ⟨t, ht⟩ := exists_nat_gt (4 * (M + 1) / a ^ 2)
  rw [div_lt_iff₀ (by positivity)] at ht
  have ht0 : (0 : ℝ) < t := by
    by_contra! h
    have : (t : ℝ) * a ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  refine ⟨a ^ 3 / (24 * t * (3 + M)), by positivity, t, by linarith, le_of_eq ?_⟩
  field_simp
  norm_num

end det

/-- **Lemma 4.** With high probability fewer than `a log₂ n` of the independent sets `A_i`
violate the trade-off `x_i/2 + w_i ≤ (1+a) log₂ n`. -/
theorem trim_whp {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, Whp half (fun n G =>
      ∀ C : Finset (Fin n), (C.card : ℝ) ≤ M * lg n →
      ∀ (s : ℕ) (A : Fin s → Finset (Fin n)) (P D : Fin s → Fin B → Finset (Fin n)),
        (∀ i, IsIndepSet G (A i)) → (∀ i, Disjoint (A i) C) →
        (∀ i, a * lg n ≤ (A i).card ∧ ((A i).card : ℝ) ≤ 3 * lg n) →
        (∀ i, A i = Finset.univ.biUnion (P i)) →
        (∀ i r r', r ≠ r' → Disjoint (P i r) (P i r')) →
        (∀ i r, D i r ⊆ C ∧ ∀ u ∈ P i r, ∀ v ∈ D i r, ¬ G.Adj u v) →
        (∀ v ∉ C, ((Finset.univ.filter fun i => v ∈ A i).card : ℝ) ≤ δ * lg n) →
        ((Finset.univ.filter fun i => ¬ ((A i).card / 2 +
          (∑ r, ((P i r).card : ℝ) * (D i r).card) / (A i).card ≤ (1 + a) * lg n)).card : ℝ) <
            a * lg n) := by
  obtain ⟨δ, hδ, t, ht, hδt⟩ := exists_trim_const ha hM
  refine ⟨δ, hδ, fun B => ?_⟩
  refine (rect_whp (by positivity : 0 < M + 3 * t) (t * (1 + B)) (le_refl 0) (by norm_num)).mono ?_
  filter_upwards [tendsto_lg.eventually_ge_atTop (3 / a ^ 2),
    tendsto_lg.eventually_ge_atTop (2 * t / a), eventually_ge_atTop 2] with n h1 h2 hn G hG
    C hC s A P D hA hAC hx hcov hPd hD hmult
  classical
  rw [div_le_iff₀ (by positivity)] at h1 h2
  exact trim_det ha hM hδ ht hδt hG (one_le_lg hn) (by linarith) (by linarith) hC Finset.univ A
    (fun _ => Finset.univ) P D (fun i _ => hA i) (fun i _ => hAC i) (fun i _ => hx i)
    (fun i _ => by simp) (fun i _ => hcov i) (fun i _ r _ r' _ => hPd i r r')
    (fun i _ r _ => hD i r) hmult

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
