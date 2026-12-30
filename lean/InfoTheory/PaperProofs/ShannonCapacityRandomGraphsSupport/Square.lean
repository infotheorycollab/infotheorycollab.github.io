import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Matching
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Trim

/-!
# Core-and-wing analysis of the strong square
-/

open scoped BigOperators
open Filter

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

/-- Cell accounting: `∑ x_i + ∑ y_l + ∑ κ ≤ Q² - |I||J|`. -/
lemma cell_bound (Q : ℕ) (I J : Finset ℕ) (hI : I ⊆ Finset.range Q) (hJ : J ⊆ Finset.range Q)
    (x y : ℕ → ℝ) (f g κ : ℕ → ℕ → ℝ)
    (hx : ∀ i ∈ I, x i ≤ Q - 2 * ∑ l ∈ Finset.range Q, f i l)
    (hy : ∀ l ∈ J, y l ≤ Q - 2 * ∑ i ∈ Finset.range Q, g l i)
    (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ l i, 0 ≤ g l i)
    (hκ : ∀ i l, κ i l = 0 ∨ κ i l = 1)
    (hκf : ∀ i ∈ I, ∀ l, κ i l = 1 → 1 ≤ f i l) (hκg : ∀ l ∈ J, ∀ i, κ i l = 1 → 1 ≤ g l i)
    (hfg : ∀ i ∈ I, ∀ l ∈ J, 1 ≤ f i l + g l i) :
    ∑ i ∈ I, x i + ∑ l ∈ J, y l + ∑ i ∈ Finset.range Q, ∑ l ∈ Finset.range Q, κ i l ≤
      (Q : ℝ) ^ 2 - I.card * J.card := by
  classical
  set R := Finset.range Q with hR
  let u : ℕ → ℝ := fun i => if i ∈ I then 1 else 0
  let v : ℕ → ℝ := fun l => if l ∈ J then 1 else 0
  have hsub : ∀ (T : Finset ℕ), T ⊆ R → ∀ h : ℕ → ℝ,
      ∑ i ∈ T, h i = ∑ i ∈ R, (if i ∈ T then 1 else 0) * h i := by
    intro T hT h
    rw [← Finset.sum_subset hT fun i _ hi => by rw [ite_eq_right hi, zero_mul]]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi, one_mul]
  have hcell : ∀ i ∈ R, ∀ l ∈ R, κ i l - 2 * (u i * f i l) - 2 * (v l * g l i) ≤
      (1 - u i) * (1 - v l) - 2 * (u i * v l) := by
    intro i _ l _
    have hf' := hf i l
    have hg' := hg l i
    by_cases hi : i ∈ I <;> by_cases hl : l ∈ J
    · have h1 : u i = 1 := ite_eq_left hi
      have h2 : v l = 1 := ite_eq_left hl
      rw [h1, h2]
      have h3 := hfg i hi l hl
      rcases hκ i l with h | h
      · rw [h]; linarith
      · have := hκf i hi l h
        have := hκg l hl i h
        rw [h]; linarith
    · have h1 : u i = 1 := ite_eq_left hi
      have h2 : v l = 0 := ite_eq_right hl
      rw [h1, h2]
      rcases hκ i l with h | h
      · rw [h]; linarith
      · have := hκf i hi l h
        rw [h]; linarith
    · have h1 : u i = 0 := ite_eq_right hi
      have h2 : v l = 1 := ite_eq_left hl
      rw [h1, h2]
      rcases hκ i l with h | h
      · rw [h]; linarith
      · have := hκg l hl i h
        rw [h]; linarith
    · have h1 : u i = 0 := ite_eq_right hi
      have h2 : v l = 0 := ite_eq_right hl
      rw [h1, h2]
      rcases hκ i l with h | h <;> rw [h] <;> linarith
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => hcell i hi l hl
  have hu : ∑ i ∈ R, u i = I.card := by
    have := hsub I hI fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    exact this.symm
  have hv : ∑ l ∈ R, v l = J.card := by
    have := hsub J hJ fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    exact this.symm
  have hRc : (R.card : ℝ) = Q := by rw [hR, Finset.card_range]
  have hrhs : ∑ i ∈ R, ∑ l ∈ R, ((1 - u i) * (1 - v l) - 2 * (u i * v l)) =
      (Q - I.card) * (Q - J.card) - 2 * (I.card * J.card) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hv, ← Finset.sum_mul,
      Finset.sum_sub_distrib, hu, hRc]
  have hxs : ∑ i ∈ I, x i ≤ I.card * Q - 2 * ∑ i ∈ R, ∑ l ∈ R, u i * f i l := by
    refine (Finset.sum_le_sum hx).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hsub I hI fun i => ∑ l ∈ R, f i l]
    congr 2
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hys : ∑ l ∈ J, y l ≤ J.card * Q - 2 * ∑ i ∈ R, ∑ l ∈ R, v l * g l i := by
    refine (Finset.sum_le_sum hy).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hsub J hJ fun l => ∑ i ∈ R, g l i, Finset.sum_comm (s := R) (t := R)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hrhs] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have h2 : ∀ i, ∑ l ∈ R, u i * f i l = u i * ∑ l ∈ R, f i l := fun i =>
    (Finset.mul_sum _ _ _).symm
  simp only [h2] at hxs
  nlinarith

section side
variable {n : ℕ} (G : SimpleGraph (Fin n)) (E : Finset (Fin n × Fin n)) (R C : Finset (Fin n))
  (fR fC : Fin n → ℕ)

/-- Class `i` of a labelled set. -/
def cls (R : Finset (Fin n)) (fR : Fin n → ℕ) (i : ℕ) : Finset (Fin n) := R.filter fun r => fR r = i

/-- Outside letters paired with `r`. -/
def outP (r : Fin n) : Finset (Fin n) := Finset.univ.filter fun c => c ∉ C ∧ (r, c) ∈ E

/-- Cover letters nonadjacent to all outside letters paired with `r`. -/
noncomputable def outD (r : Fin n) : Finset (Fin n) := by
  classical exact C.filter fun c => ∀ y ∈ outP E C r, ¬ G.Adj y c

/-- The outside letters of the wing class `i`. -/
def wingA (i : ℕ) : Finset (Fin n) := (cls R fR i).biUnion (outP E C)

/-- The trade-off quantity of a wing class. -/
noncomputable def wingW (i : ℕ) : ℝ :=
  (∑ r ∈ cls R fR i, ((outP E C r).card : ℝ) * (outD G E C r).card) / (wingA E R C fR i).card

/-- Weighted share of the class `i` that blocks the cover class `l`. -/
noncomputable def shareF (i l : ℕ) : ℝ :=
  ∑ r ∈ cls R fR i, ((outP E C r).card : ℝ) / (wingA E R C fR i).card *
    ind (∃ c ∈ outD G E C r, fC c = l)

variable {G E R C fR fC}

lemma mem_outP {r c : Fin n} : c ∈ outP E C r ↔ c ∉ C ∧ (r, c) ∈ E := by simp [outP]

lemma mem_outD {r c : Fin n} : c ∈ outD G E C r ↔ c ∈ C ∧ ∀ y ∈ outP E C r, ¬ G.Adj y c := by
  classical
  unfold outD; rw [Finset.mem_filter]

lemma shareF_nonneg (i l : ℕ) : 0 ≤ shareF G E R C fR fC i l :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (ind_nonneg _)

section indep
variable (hE : PairIndep G E) (hR : ∀ i, G.IsClique ((cls R fR i : Finset (Fin n)) : Set (Fin n)))
include hE hR

/-- Within a clique class, a second letter determines the word. -/
lemma cls_unique {i : ℕ} {r r' c c' : Fin n} (hr : r ∈ cls R fR i) (hr' : r' ∈ cls R fR i)
    (h : (r, c) ∈ E) (h' : (r', c') ∈ E) (hc : Compat G c c') : r = r' ∧ c = c' := by
  by_contra hne
  refine hE _ h _ h' (fun heq => hne ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩) ?_ hc
  by_cases hrr : r = r'
  · exact Or.inl hrr
  · exact Or.inr (hR i (Finset.mem_coe.2 hr) (Finset.mem_coe.2 hr') hrr)

lemma outP_disjoint {i : ℕ} : ∀ r ∈ cls R fR i, ∀ r' ∈ cls R fR i, r ≠ r' →
    Disjoint (outP E C r) (outP E C r') := by
  intro r hr r' hr' hne
  refine Finset.disjoint_left.2 fun c hc hc' => hne ?_
  exact (cls_unique hE hR hr hr' (mem_outP.1 hc).2 (mem_outP.1 hc').2 (Or.inl rfl)).1

lemma wingA_indep (i : ℕ) : IsIndepSet G (wingA E R C fR i) := by
  intro c hc c' hc' hadj
  obtain ⟨r, hr, hc⟩ := Finset.mem_biUnion.1 hc
  obtain ⟨r', hr', hc'⟩ := Finset.mem_biUnion.1 hc'
  exact hadj.ne (cls_unique hE hR hr hr' (mem_outP.1 hc).2 (mem_outP.1 hc').2 (Or.inr hadj)).2

lemma wingA_card (i : ℕ) : (wingA E R C fR i).card = ∑ r ∈ cls R fR i, (outP E C r).card :=
  Finset.card_biUnion (outP_disjoint hE hR)

lemma share_weights {i : ℕ} (hpos : 0 < (wingA E R C fR i).card) :
    ∑ r ∈ cls R fR i, ((outP E C r).card : ℝ) / (wingA E R C fR i).card = 1 := by
  rw [← Finset.sum_div, div_eq_one_iff_eq (by exact_mod_cast hpos.ne'), wingA_card hE hR i]
  push_cast; rfl

/-- If every nonempty piece blocks the cover class `l` then the share is at least one. -/
lemma shareF_ge_one {i l : ℕ} (hpos : 0 < (wingA E R C fR i).card)
    (h : ∀ r ∈ cls R fR i, (outP E C r).Nonempty → ∃ c ∈ outD G E C r, fC c = l) :
    1 ≤ shareF G E R C fR fC i l := by
  rw [← share_weights (C := C) hE hR hpos]
  refine Finset.sum_le_sum fun r hr => ?_
  rcases (outP E C r).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp
  · rw [ind_true (h r hr h0), mul_one]

omit hE hR in
lemma shareF_marginal (i Q : ℕ) :
    ∑ l ∈ Finset.range Q, shareF G E R C fR fC i l ≤ wingW G E R C fR i := by
  classical
  unfold shareF wingW
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.mul_sum]
  have h1 : ∑ l ∈ Finset.range Q, ind (∃ c ∈ outD G E C r, fC c = l) ≤ (outD G E C r).card := by
    have h2 : ∑ l ∈ Finset.range Q, ind (∃ c ∈ outD G E C r, fC c = l) =
        (((Finset.range Q).filter fun l => ∃ c ∈ outD G E C r, fC c = l).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun l _ => by
        by_cases h : ∃ c ∈ outD G E C r, fC c = l <;> simp only [ind, h, ite_true, ite_false]
    rw [h2]
    have h3 : ((Finset.range Q).filter fun l => ∃ c ∈ outD G E C r, fC c = l) ⊆
        (outD G E C r).image fC := fun l hl => by
      obtain ⟨-, c, hc, h⟩ := Finset.mem_filter.1 hl
      exact Finset.mem_image.2 ⟨c, hc, h⟩
    exact_mod_cast (Finset.card_le_card h3).trans Finset.card_image_le
  calc _ ≤ ((outP E C r).card : ℝ) / (wingA E R C fR i).card * (outD G E C r).card := by gcongr
    _ = _ := by ring

/-- A core word in the cell `(i,l)` blocks the cover class `l` for every piece of class `i`. -/
lemma core_blocks {i l : ℕ} (hpos : 0 < (wingA E R C fR i).card) {r c : Fin n}
    (hr : r ∈ cls R fR i) (hc : c ∈ cls C fC l) (h : (r, c) ∈ E) :
    1 ≤ shareF G E R C fR fC i l := by
  obtain ⟨hcC, hcl⟩ := Finset.mem_filter.1 hc
  refine shareF_ge_one hE hR hpos fun r' hr' _ => ⟨c, mem_outD.2 ⟨hcC, fun y hy hadj => ?_⟩, hcl⟩
  have := (cls_unique hE hR hr' hr (mem_outP.1 hy).2 h (Or.inr hadj)).2
  exact (mem_outP.1 hy).1 (this ▸ hcC)

/-- The wing consists of the outside letters of all classes. -/
lemma wing_card {Q : ℕ} (hQ : ∀ r ∈ R, fR r < Q) :
    (E.filter fun x => x.1 ∈ R ∧ x.2 ∉ C).card =
      ∑ i ∈ Finset.range Q, (wingA E R C fR i).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin n × Fin n => fR x.1)
    (t := Finset.range Q) (fun x hx => Finset.mem_coe.2 (Finset.mem_range.2
      (hQ _ (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2.1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hi⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxE, hxR, hxC⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_biUnion.2 ⟨x.1, Finset.mem_filter.2 ⟨hxR, hi⟩, mem_outP.2 ⟨hxC, hxE⟩⟩
  · intro x hx y hy hxy
    obtain ⟨hx, hi⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxE, hxR, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨hy, hi'⟩ := Finset.mem_filter.1 hy
    obtain ⟨hyE, hyR, -⟩ := Finset.mem_filter.1 hy
    exact Prod.ext (cls_unique hE hR (Finset.mem_filter.2 ⟨hxR, hi⟩)
      (Finset.mem_filter.2 ⟨hyR, hi'⟩) hxE hyE (Or.inl hxy)).1 hxy
  · intro c hc
    obtain ⟨r, hr, hc⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨hrR, hri⟩ := Finset.mem_filter.1 hr
    obtain ⟨hcC, hrc⟩ := mem_outP.1 hc
    exact ⟨(r, c), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hrc, hrR, hcC⟩, hri⟩, rfl⟩

/-- Summary for one side: all but few outside words lie in active classes. -/
lemma side_summary {a M δ : ℝ} {t B Q : ℕ} (ha : 0 < a) (hM : 0 < M) (hδ : 0 < δ)
    (ht : 4 * (M + 1) < a ^ 2 * t) (hδt : (3 + M) * (6 * t * δ / a) ≤ a ^ 2 / 4)
    (hG : RectEvent (M + 3 * t) (t * (1 + B)) 0 n G) (hL1 : 1 ≤ lg n) (hLa : 3 ≤ a ^ 2 * lg n)
    (hLt : 2 * t ≤ a * lg n) (hα : ∀ A : Finset (Fin n), IsIndepSet G A → (A.card : ℝ) ≤ 3 * lg n)
    (hC : (C.card : ℝ) ≤ M * lg n) (hB : ∀ i, (cls R fR i).card ≤ B) (hQ : ∀ r ∈ R, fR r < Q)
    (hmult : ∀ x ∈ E, x.2 ∉ C → ((E.filter fun y => y.2 = x.2).card : ℝ) ≤ δ * lg n) :
    ∃ I ⊆ Finset.range Q, (∀ i ∈ I, 0 < (wingA E R C fR i).card ∧
        ((wingA E R C fR i).card : ℝ) / 2 + wingW G E R C fR i ≤ (1 + a) * lg n) ∧
      ((E.filter fun x => x.1 ∈ R ∧ x.2 ∉ C).card : ℝ) ≤
        ∑ i ∈ I, ((wingA E R C fR i).card : ℝ) + Q * (a * lg n) + 3 * a * lg n ^ 2 := by
  classical
  have hL0 : 0 < lg n := by linarith
  set A := wingA E R C fR with hA
  set big := (Finset.range Q).filter fun i => a * lg n ≤ (A i).card with hbig
  have hAC : ∀ i, Disjoint (A i) C := fun i => Finset.disjoint_left.2 fun c hc hcC => by
    obtain ⟨r, -, hc⟩ := Finset.mem_biUnion.1 hc
    exact (mem_outP.1 hc).1 hcC
  have hA3 : ∀ i, ((A i).card : ℝ) ≤ 3 * lg n := fun i => hα _ (wingA_indep hE hR i)
  have htrim := trim_det ha hM hδ ht hδt hG hL1 hLa hLt hC big A (fun i => cls R fR i)
    (fun _ r => outP E C r) (fun _ r => outD G E C r) (fun i _ => wingA_indep hE hR i)
    (fun i _ => hAC i) (fun i hi => ⟨(Finset.mem_filter.1 hi).2, hA3 i⟩) (fun i _ => hB i)
    (fun i _ => rfl) (fun i _ => outP_disjoint hE hR)
    (fun i _ r _ => ⟨fun c hc => (mem_outD.1 hc).1, fun u hu v hv => (mem_outD.1 hv).2 u hu⟩)
    (fun v hv => by
      rcases (big.filter fun i => v ∈ A i).eq_empty_or_nonempty with h0 | ⟨i0, hi0⟩
      · rw [h0]; simp; positivity
      · obtain ⟨r0, -, hv0⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hi0).2
        refine le_trans ?_ (hmult (r0, v) (mem_outP.1 hv0).2 hv)
        have hsub : (big.filter fun i => v ∈ A i) ⊆
            (E.filter fun y => y.2 = v).image fun y => fR y.1 := by
          intro i hi
          obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hi).2
          exact Finset.mem_image.2 ⟨(r, v), Finset.mem_filter.2 ⟨(mem_outP.1 hvr).2, rfl⟩,
            (Finset.mem_filter.1 hr).2⟩
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le)
  set bad := big.filter fun i => ¬ ((A i).card / 2 + (∑ r ∈ cls R fR i,
    ((outP E C r).card : ℝ) * (outD G E C r).card) / (A i).card ≤ (1 + a) * lg n) with hbad
  refine ⟨big \ bad, Finset.sdiff_subset.trans (Finset.filter_subset _ _), fun i hi => ?_, ?_⟩
  · obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) < (A i).card := lt_of_lt_of_le (by positivity) (Finset.mem_filter.1 hi1).2
      exact_mod_cast this
    · by_contra h
      exact hi2 (Finset.mem_filter.2 ⟨hi1, h⟩)
  · rw [wing_card (C := C) hE hR hQ]
    push_cast
    have h1 : ∑ i ∈ Finset.range Q, ((A i).card : ℝ) =
        ∑ i ∈ big, ((A i).card : ℝ) +
          ∑ i ∈ (Finset.range Q).filter fun i => ¬ a * lg n ≤ (A i).card, ((A i).card : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h2 : ∑ i ∈ (Finset.range Q).filter (fun i => ¬ a * lg n ≤ (A i).card), ((A i).card : ℝ) ≤
        Q * (a * lg n) := by
      refine (Finset.sum_le_card_nsmul _ _ (a * lg n) fun i hi =>
        (not_le.1 (Finset.mem_filter.1 hi).2).le).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Finset.card_filter_le (Finset.range Q) fun i => ¬ a * lg n ≤ (A i).card
      rw [Finset.card_range] at this
      exact_mod_cast this
    have h3 : ∑ i ∈ big, ((A i).card : ℝ) =
        ∑ i ∈ big \ bad, ((A i).card : ℝ) + ∑ i ∈ bad, ((A i).card : ℝ) :=
      (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
    have h4 : ∑ i ∈ bad, ((A i).card : ℝ) ≤ 3 * a * lg n ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ (3 * lg n) fun i _ => hA3 i).trans ?_
      rw [nsmul_eq_mul]
      nlinarith
    linarith

end indep
end side

lemma PairIndep.swap {V : Type*} [DecidableEq V] {G : SimpleGraph V} {E : Finset (V × V)}
    (h : PairIndep G E) : PairIndep G (E.image Prod.swap) := by
  intro x hx y hy hxy h1 h2
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
  exact h x' hx' y' hy' (fun h => hxy (by rw [h])) h2 h1

lemma card_filter_swap {V : Type*} [DecidableEq V] (E : Finset (V × V)) (P : V × V → Prop)
    [DecidablePred P] : ((E.image Prod.swap).filter P).card = (E.filter fun x => P x.swap).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]

/-- The core-and-wing bound for a code with small covers and small outside multiplicities. -/
theorem square_core {n : ℕ} {G : SimpleGraph (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : PairIndep G E) {R C : Finset (Fin n)} (hcover : ∀ x ∈ E, x.1 ∈ R ∨ x.2 ∈ C)
    {a M δ : ℝ} {t B Q : ℕ} (ha : 0 < a) (hM : 0 < M) (hδ : 0 < δ)
    (ht : 4 * (M + 1) < a ^ 2 * t) (hδt : (3 + M) * (6 * t * δ / a) ≤ a ^ 2 / 4)
    (hG : RectEvent (M + 3 * t) (t * (1 + B)) 0 n G) (hL1 : 1 ≤ lg n) (hLa : 3 ≤ a ^ 2 * lg n)
    (hLt : 2 * t ≤ a * lg n) (hα : ∀ A : Finset (Fin n), IsIndepSet G A → (A.card : ℝ) ≤ 3 * lg n)
    (hRc : (R.card : ℝ) ≤ M * lg n) (hCc : (C.card : ℝ) ≤ M * lg n)
    (hRp : CliquePartition G R Q B) (hCp : CliquePartition G C Q B)
    (hQ : (2 + 2 * a) * lg n ≤ Q)
    (hm2 : ∀ x ∈ E, x.2 ∉ C → ((E.filter fun y => y.2 = x.2).card : ℝ) ≤ δ * lg n)
    (hm1 : ∀ x ∈ E, x.1 ∉ R → ((E.filter fun y => y.1 = x.1).card : ℝ) ≤ δ * lg n) :
    ∃ I J : ℕ, (E.card : ℝ) ≤ (Q : ℝ) ^ 2 - I * J + 2 * (Q * (a * lg n) + 3 * a * lg n ^ 2) ∧
      ((E.filter fun x => x.2 ∉ C).card : ℝ) ≤
        3 * lg n * I + Q * (a * lg n) + 3 * a * lg n ^ 2 ∧
      ((E.filter fun x => x.1 ∉ R).card : ℝ) ≤
        3 * lg n * J + Q * (a * lg n) + 3 * a * lg n ^ 2 := by
  classical
  obtain ⟨fR, hfR, hR⟩ := hRp
  obtain ⟨fC, hfC, hCl⟩ := hCp
  set E' := E.image Prod.swap with hE'
  have hE's := hE.swap
  have hmemE' : ∀ {r c}, (c, r) ∈ E' ↔ (r, c) ∈ E := by
    intro r c
    rw [hE', Finset.mem_image]
    exact ⟨fun ⟨x, hx, h⟩ => by obtain ⟨x1, x2⟩ := x; cases h; exact hx, fun h => ⟨_, h, rfl⟩⟩
  have hRcl : ∀ i, G.IsClique ((cls R fR i : Finset (Fin n)) : Set (Fin n)) := fun i => (hR i).1
  have hCcl : ∀ i, G.IsClique ((cls C fC i : Finset (Fin n)) : Set (Fin n)) := fun i => (hCl i).1
  obtain ⟨I, hI, hI1, hI2⟩ := side_summary (C := C) hE hRcl ha hM hδ ht hδt hG hL1 hLa hLt hα hCc
    (fun i => (hR i).2) hfR hm2
  obtain ⟨J, hJ, hJ1, hJ2⟩ := side_summary (C := R) hE's hCcl ha hM hδ ht hδt hG hL1 hLa hLt hα hRc
    (fun i => (hCl i).2) hfC (fun x hx hxR => by
      have h1 : x.swap ∈ E := (hmemE' (r := x.2) (c := x.1)).1 hx
      rw [card_filter_swap]
      exact hm1 x.swap h1 hxR)
  rw [card_filter_swap] at hJ2
  have hL0 : 0 < lg n := by linarith
  let κ : ℕ → ℕ → ℝ := fun i l =>
    ((E.filter fun x => x.1 ∈ cls R fR i ∧ x.2 ∈ cls C fC l).card : ℝ)
  have hκ1 : ∀ i l, (E.filter fun x => x.1 ∈ cls R fR i ∧ x.2 ∈ cls C fC l).card ≤ 1 := by
    intro i l
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    obtain ⟨hx, hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hy, hy1, hy2⟩ := Finset.mem_filter.1 hy
    have hc : Compat G x.2 y.2 := by
      by_cases h : x.2 = y.2
      · exact Or.inl h
      · exact Or.inr (hCcl l (Finset.mem_coe.2 hx2) (Finset.mem_coe.2 hy2) h)
    have := cls_unique hE hRcl hx1 hy1 (c := x.2) (c' := y.2) hx hy hc
    exact Prod.ext this.1 this.2
  have hκword : ∀ i l, κ i l = 1 → ∃ r ∈ cls R fR i, ∃ c ∈ cls C fC l, (r, c) ∈ E := by
    intro i l h
    have h1 : 0 < (E.filter fun x => x.1 ∈ cls R fR i ∧ x.2 ∈ cls C fC l).card := by
      have : (0 : ℝ) < κ i l := by rw [h]; norm_num
      exact (Nat.cast_pos (α := ℝ)).1 this
    obtain ⟨x, hx⟩ := Finset.card_pos.1 h1
    obtain ⟨hx, hx1, hx2⟩ := Finset.mem_filter.1 hx
    exact ⟨x.1, hx1, x.2, hx2, hx⟩
  have hcell := cell_bound Q I J hI hJ (fun i => ((wingA E R C fR i).card : ℝ))
    (fun l => ((wingA E' C R fC l).card : ℝ)) (shareF G E R C fR fC) (shareF G E' C R fC fR) κ
    (fun i hi => by
      have h1 := (hI1 i hi).2
      have h2 := shareF_marginal (G := G) (E := E) (R := R) (C := C) (fR := fR) (fC := fC) i Q
      linarith)
    (fun l hl => by
      have h1 := (hJ1 l hl).2
      have h2 := shareF_marginal (G := G) (E := E') (R := C) (C := R) (fR := fC) (fC := fR) l Q
      linarith)
    shareF_nonneg shareF_nonneg
    (fun i l => by
      have h := hκ1 i l
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
      · left; simp only [κ, h, Nat.cast_zero]
      · right; simp only [κ, h, Nat.cast_one])
    (fun i hi l h => by
      obtain ⟨r, hr, c, hc, hrc⟩ := hκword i l h
      exact core_blocks hE hRcl (hI1 i hi).1 hr hc hrc)
    (fun l hl i h => by
      obtain ⟨r, hr, c, hc, hrc⟩ := hκword i l h
      exact core_blocks hE's hCcl (hJ1 l hl).1 hc hr (hmemE'.2 hrc))
    (fun i hi l hl => by
      by_cases hall : ∀ r ∈ cls R fR i, (outP E C r).Nonempty → ∃ c ∈ outD G E C r, fC c = l
      · have h1 := shareF_ge_one (fC := fC) hE hRcl (hI1 i hi).1 hall
        have h2 := shareF_nonneg (G := G) (E := E') (R := C) (C := R) (fR := fC) (fC := fR) l i
        linarith
      · push Not at hall
        obtain ⟨r, hr, -, hno⟩ := hall
        have h1 := shareF_ge_one (C := R) (fC := fR) hE's hCcl (hJ1 l hl).1 (l := i) (by
          intro c hc _
          obtain ⟨hcC, hcl⟩ := Finset.mem_filter.1 hc
          obtain ⟨hrR, hri⟩ := Finset.mem_filter.1 hr
          refine ⟨r, mem_outD.2 ⟨hrR, fun x hx hadj => ?_⟩, hri⟩
          have hcD : c ∉ outD G E C r := fun h => hno c h hcl
          rw [mem_outD] at hcD
          push Not at hcD
          obtain ⟨y, hy, hyc⟩ := hcD hcC
          obtain ⟨hyC, hry⟩ := mem_outP.1 hy
          obtain ⟨-, hxc⟩ := mem_outP.1 hx
          refine hE _ hry _ (hmemE'.1 hxc) (fun h => hyC ?_) (Or.inr hadj.symm) (Or.inr hyc)
          rw [show y = c from congrArg Prod.snd h]; exact hcC)
        have h2 := shareF_nonneg (G := G) (E := E) (R := R) (C := C) (fR := fR) (fC := fC) i l
        linarith)
  -- counting the words
  have hcore : ((E.filter fun x => x.1 ∈ R ∧ x.2 ∈ C).card : ℝ) =
      ∑ i ∈ Finset.range Q, ∑ l ∈ Finset.range Q, κ i l := by
    have h1 : (E.filter fun x => x.1 ∈ R ∧ x.2 ∈ C).card =
        ∑ q ∈ Finset.range Q ×ˢ Finset.range Q,
          (E.filter fun x => x.1 ∈ cls R fR q.1 ∧ x.2 ∈ cls C fC q.2).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin n × Fin n => (fR x.1, fC x.2))
        (t := Finset.range Q ×ˢ Finset.range Q)]
      · refine Finset.sum_congr rfl fun q _ => ?_
        congr 1; ext x
        simp only [Finset.mem_filter, cls, Prod.ext_iff]
        tauto
      · intro x hx
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        exact Finset.mem_coe.2 (Finset.mem_product.2
          ⟨Finset.mem_range.2 (hfR _ h1), Finset.mem_range.2 (hfC _ h2)⟩)
    rw [h1, Finset.sum_product]; push_cast; rfl
  have hw1 : (E.filter fun x => x.2 ∉ C) = E.filter fun x => x.1 ∈ R ∧ x.2 ∉ C := by
    refine Finset.filter_congr fun x hx => ⟨fun h => ⟨(hcover x hx).resolve_right h, h⟩, fun h => h.2⟩
  have hw2 : (E.filter fun x => x.1 ∉ R) = E.filter fun x => x.swap.1 ∈ C ∧ x.swap.2 ∉ R := by
    refine Finset.filter_congr fun x hx => ⟨fun h => ⟨(hcover x hx).resolve_left h, h⟩, fun h => h.2⟩
  have htot : (E.card : ℝ) ≤ (E.filter fun x => x.1 ∈ R ∧ x.2 ∈ C).card +
      (E.filter fun x => x.2 ∉ C).card + (E.filter fun x => x.1 ∉ R).card := by
    have h1 : E ⊆ (E.filter fun x => x.1 ∈ R ∧ x.2 ∈ C) ∪ (E.filter fun x => x.2 ∉ C) ∪
        E.filter fun x => x.1 ∉ R := by
      intro x hx
      by_cases h1 : x.1 ∈ R
      · by_cases h2 : x.2 ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h1, h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h1⟩)
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h2
  have hIx : ∑ i ∈ I, ((wingA E R C fR i).card : ℝ) ≤ 3 * lg n * I.card := by
    refine (Finset.sum_le_card_nsmul _ _ (3 * lg n) fun i _ => hα _ (wingA_indep hE hRcl i)).trans
      (le_of_eq ?_)
    rw [nsmul_eq_mul]; ring
  have hJy : ∑ l ∈ J, ((wingA E' C R fC l).card : ℝ) ≤ 3 * lg n * J.card := by
    refine (Finset.sum_le_card_nsmul _ _ (3 * lg n) fun i _ => hα _ (wingA_indep hE's hCcl i)).trans
      (le_of_eq ?_)
    rw [nsmul_eq_mul]; ring
  rw [← hw1] at hI2
  rw [← hw2] at hJ2
  refine ⟨I.card, J.card, ?_, by linarith, by linarith⟩
  rw [hcore] at htot
  linarith

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
