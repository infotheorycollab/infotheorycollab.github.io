import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Asymptotics
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.PosteriorBound

/-! Isolated vertices: exact probabilities given the labels, and second moments. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

/-- Slots at `v` whose other vertices satisfy `P`. -/
def starSlots (d : ℕ) (v : Fin n) (P : Fin n → Prop) [DecidablePred P] : Hypergraph n :=
  (slots n d).filter fun e => v ∈ e ∧ ∀ u ∈ e, u ≠ v → P u

theorem starSlots_card (hd : 1 ≤ d) (v : Fin n) (P : Fin n → Prop) [DecidablePred P] :
    (starSlots d v P).card = (univ.filter fun u => u ≠ v ∧ P u).card.choose (d - 1) := by
  rw [← Finset.card_powersetCard]
  symm
  refine Finset.card_bij (fun e _ => insert v e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_powersetCard] at he
    have hv : v ∉ e := fun h => by simpa using he.1 h
    simp only [starSlots, slots, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    refine ⟨by rw [Finset.card_insert_of_notMem hv]; omega, mem_insert_self _ _, ?_⟩
    intro u hu huv
    have := he.1 (Finset.mem_of_mem_insert_of_ne hu huv)
    simp only [Finset.mem_filter, mem_univ, true_and] at this
    exact this.2
  · intro e he e' he' h
    rw [Finset.mem_powersetCard] at he he'
    have hv : v ∉ e := fun h => by simpa using he.1 h
    have hv' : v ∉ e' := fun h => by simpa using he'.1 h
    rw [← Finset.erase_insert hv, ← Finset.erase_insert hv', h]
  · intro e he
    simp only [starSlots, slots, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at he
    refine ⟨e.erase v, ?_, Finset.insert_erase he.2.1⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun u hu => ?_, by rw [Finset.card_erase_of_mem he.2.1]; omega⟩
    simp only [Finset.mem_filter, mem_univ, true_and]
    exact ⟨Finset.ne_of_mem_erase hu, he.2.2 u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)⟩

theorem card_class_erase (σ : Fin n → Fin q) (v : Fin n) (r : Fin q) :
    (univ.filter fun u => u ≠ v ∧ σ u = r).card =
      classSize σ r - if σ v = r then 1 else 0 := by
  unfold classSize
  have : (univ.filter fun u => u ≠ v ∧ σ u = r) = (univ.filter fun u => σ u = r).erase v := by
    ext u; simp
  rw [this]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (by simpa using h)]
  · rw [Finset.erase_eq_of_notMem (by simpa using h), Nat.sub_zero]

/-- All slots at `v`. -/
def star (d : ℕ) (v : Fin n) : Hypergraph n := (slots n d).filter fun e => v ∈ e

theorem star_card (hd : 1 ≤ d) (v : Fin n) : (star d v).card = (n - 1).choose (d - 1) := by
  have h := starSlots_card hd v (fun _ => True)
  have h1 : starSlots d v (fun _ => True) = star d v := by simp [starSlots, star]
  have h2 : (univ.filter fun u : Fin n => u ≠ v ∧ True) = univ.erase v := by ext; simp
  rw [← h1, h, h2, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem star_mono (hd : 2 ≤ d) (σ : Fin n → Fin q) (v : Fin n) :
    (star d v).filter (fun e => Monochromatic σ e) = starSlots d v (fun u => σ u = σ v) := by
  ext e
  simp only [star, starSlots, Finset.mem_filter, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hv => ?_
  constructor
  · intro h u hu _; exact h u hu v hv
  · intro h u hu w hw
    have (z) (hz : z ∈ e) : σ z = σ v := by
      by_cases hzv : z = v
      · rw [hzv]
      · exact h z hz hzv
    rw [this u hu, this w hw]

/-- Indicator that `w` is isolated. -/
def isoInd (w : Fin n) (G : Hypergraph n) : ℝ := if ∀ e ∈ G, w ∉ e then 1 else 0

theorem isoInd_eq {G : Hypergraph n} (hG : G ⊆ slots n d) (w : Fin n) :
    isoInd w G = if Disjoint G (star d w) then 1 else 0 := by
  unfold isoInd
  congr 1
  rw [Finset.disjoint_left]
  refine propext ⟨fun h e he hs => h e he (Finset.mem_filter.mp hs).2, fun h e he hw => ?_⟩
  exact h he (Finset.mem_filter.mpr ⟨hG he, hw⟩)

theorem isoInd_mem (w : Fin n) (G : Hypergraph n) : 0 ≤ isoInd w G ∧ isoInd w G ≤ 1 := by
  unfold isoInd; split_ifs <;> norm_num

/-- Isolation probability of a vertex whose class has `m` elements. -/
def isoProb (d : ℕ) (x y : ℝ) (n m : ℕ) : ℝ :=
  (1 - x) ^ (m - 1).choose (d - 1) *
    (1 - y) ^ ((n - 1).choose (d - 1) - (m - 1).choose (d - 1))

theorem prod_star (hd : 2 ≤ d) (x y : ℝ) (σ : Fin n → Fin q) (w : Fin n) :
    ∏ e ∈ star d w, (1 - edgeProb x y σ e) = isoProb d x y n (classSize σ (σ w)) := by
  have : ∀ e ∈ star d w, 1 - edgeProb x y σ e =
      if Monochromatic σ e then 1 - x else 1 - y := by
    intro e _; unfold edgeProb; split_ifs <;> rfl
  rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : ((star d w).filter fun e => Monochromatic σ e).card =
      (classSize σ (σ w) - 1).choose (d - 1) := by
    rw [star_mono hd, starSlots_card (by omega), card_class_erase, if_pos rfl]
  have h2 := Finset.card_filter_add_card_filter_not (s := star d w) (fun e => Monochromatic σ e)
  rw [h1, star_card (by omega)] at h2
  unfold isoProb
  rw [h1]
  congr 2
  omega

theorem edgeExp_isoInd (hd : 2 ≤ d) (x y : ℝ) (σ : Fin n → Fin q) (w : Fin n) :
    edgeExp (slots n d) (edgeProb x y σ) (isoInd w) =
      isoProb d x y n (classSize σ (σ w)) := by
  rw [edgeExp_congr (fun _ _ => rfl) fun G hG => isoInd_eq hG w,
    edgeExp_avoid _ (show star d w ⊆ slots n d from Finset.filter_subset _ _), prod_star hd]

theorem one_sub_sum_le_prod {α : Type*} (s : Finset α) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h1 i (mem_insert_of_mem hi)
    have ha0 := h0 a (mem_insert_self _ _)
    have ha1 := h1 a (mem_insert_self _ _)
    have hs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha1)]

theorem star_inter_card (hd : 2 ≤ d) {w w' : Fin n} (h : w ≠ w') :
    (star d w ∩ star d w').card ≤ (n - 2).choose (d - 2) := by
  have hc : ((univ : Finset (Fin n)) \ {w, w'}).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair h]
  rw [← hc, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun e => e \ {w, w'}) ?_ ?_
  · intro e he
    simp only [star, slots, Finset.coe_inter, Finset.coe_filter, Set.mem_inter_iff,
      Set.mem_setOf_eq, Finset.mem_powersetCard, Finset.subset_univ, true_and] at he
    refine Finset.mem_coe.mpr <| Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset (by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact he.1.2
      · exact he.2.2), Finset.card_pair h, he.1.1]
  · intro e he e' he' hee
    simp only [star, slots, Finset.coe_inter, Finset.coe_filter, Set.mem_inter_iff,
      Set.mem_setOf_eq, Finset.mem_powersetCard, Finset.subset_univ, true_and] at he he'
    have hs (e : Finset (Fin n)) (h1 : w ∈ e) (h2 : w' ∈ e) : e \ {w, w'} ∪ {w, w'} = e :=
      Finset.sdiff_union_of_subset (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption)
    simp only at hee
    rw [← hs e he.1.2 he.2.2, ← hs e' he'.1.2 he'.2.2, hee]

/-- Pair isolation is close to the product of the marginals. -/
theorem edgeExp_isoInd_pair (hd : 2 ≤ d) {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y)
    (hy1 : y < 1) (hxz : x ≤ z) (hyz : y ≤ z) (σ : Fin n → Fin q) {w w' : Fin n} (h : w ≠ w') :
    |edgeExp (slots n d) (edgeProb x y σ) (fun G => isoInd w G * isoInd w' G) -
      isoProb d x y n (classSize σ (σ w)) * isoProb d x y n (classSize σ (σ w'))| ≤
      (n - 2).choose (d - 2) * z := by
  have hsub (w : Fin n) : star d w ⊆ slots n d := Finset.filter_subset _ _
  have hp := fun e => edgeProb_mem hx hx1.le hy hy1.le σ e
  have h2 : edgeExp (slots n d) (edgeProb x y σ) (fun G => isoInd w G * isoInd w' G) =
      ∏ e ∈ star d w ∪ star d w', (1 - edgeProb x y σ e) := by
    rw [← edgeExp_avoid _ (Finset.union_subset (hsub w) (hsub w'))]
    refine edgeExp_congr (fun _ _ => rfl) fun G hG => ?_
    rw [isoInd_eq hG, isoInd_eq hG]
    by_cases h1 : Disjoint G (star d w) <;> by_cases h2 : Disjoint G (star d w') <;>
      simp [h1, h2, Finset.disjoint_union_right]
  rw [h2, ← prod_star hd, ← prod_star hd, ← Finset.prod_union_inter]
  set A := ∏ e ∈ star d w ∪ star d w', (1 - edgeProb x y σ e)
  set B := ∏ e ∈ star d w ∩ star d w', (1 - edgeProb x y σ e)
  have hA0 : 0 ≤ A := Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2
  have hA1 : A ≤ 1 := Finset.prod_le_one₀ (fun e _ => sub_nonneg.mpr (hp e).2)
    fun e _ => by linarith [(hp e).1]
  have hB1 : B ≤ 1 := Finset.prod_le_one₀ (fun e _ => sub_nonneg.mpr (hp e).2)
    fun e _ => by linarith [(hp e).1]
  have hz : 0 ≤ z := hx.trans hxz
  have hB : 1 - (n - 2).choose (d - 2) * z ≤ B := by
    refine le_trans ?_ (one_sub_sum_le_prod _ _ (fun e _ => (hp e).1) fun e _ => (hp e).2)
    have : ∑ e ∈ star d w ∩ star d w', edgeProb x y σ e ≤ (n - 2).choose (d - 2) * z := by
      refine (Finset.sum_le_card_nsmul _ _ z fun e _ => ?_).trans ?_
      · unfold edgeProb; split_ifs <;> assumption
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast star_inter_card hd h) hz
    linarith
  rw [show A - A * B = A * (1 - B) by ring, abs_of_nonneg (mul_nonneg hA0 (by linarith))]
  nlinarith

/-- The set of the first `m` vertices. -/
def firstVertices (n m : ℕ) : Finset (Fin n) := univ.filter fun v => v.val < m

theorem firstVertices_card {n m : ℕ} (h : m ≤ n) : (firstVertices n m).card = m := by
  unfold firstVertices
  rw [Fin.card_filter_val_lt, min_eq_right h]

theorem isolated_class_card (R : Finset (Fin n)) (G : Hypergraph n) (σ : Fin n → Fin q)
    (r : Fin q) : (((isolated R G).filter fun w => σ w = r).card : ℝ) =
      ∑ w ∈ R.filter (fun w => σ w = r), isoInd w G := by
  unfold isolated isoInd
  rw [Finset.filter_comm, Finset.card_filter]
  push_cast
  rfl

/-- Limits of the isolation probability. -/
theorem isoProb_tendsto (hq : 2 ≤ q) (hd : 2 ≤ d) {x y : ℕ → ℝ} {α β : ℝ}
    (hx : Tendsto (fun n => slotDegree n d * x n) atTop (𝓝 α))
    (hy : Tendsto (fun n => slotDegree n d * y n) atTop (𝓝 β)) {ν : ℕ → ℕ}
    (hν : NearBalanced q ν) :
    Tendsto (fun n => isoProb d (x n) (y n) n (ν n)) atTop
      (𝓝 (Real.exp (-(α * (1 / (q : ℝ)) ^ (d - 1) + β * (1 - (1 / (q : ℝ)) ^ (d - 1)))))) := by
  have hN := slotDegree_tendsto hd
  have h1 := class_choose_ratio (d := d) (by omega : 0 < q) hν 1
  have h2 : Tendsto (fun n => (((n - 1).choose (d - 1) - (ν n - 1).choose (d - 1) : ℕ) : ℝ) /
      slotDegree n d) atTop (𝓝 (1 - (1 / (q : ℝ)) ^ (d - 1))) := by
    refine (tendsto_const_nhds.sub h1).congr' ?_
    have hq' : (1 : ℝ) / q < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < q)
    filter_upwards [hN.eventually_gt_atTop 0, (hν.div_tendsto (by omega)).eventually_lt_const hq',
      eventually_gt_atTop 0] with n hn hlt hn0
    have hle : ν n ≤ n := by
      rw [div_lt_one (by exact_mod_cast hn0)] at hlt
      exact_mod_cast hlt.le
    rw [Nat.cast_sub (Nat.choose_le_choose _ (by omega)), sub_div]
    congr 1
    exact (div_self hn.ne').symm
  have h3 := (one_sub_pow_tendsto hN hx h1).mul (one_sub_pow_tendsto hN hy h2)
  rw [← Real.exp_add, ← neg_add] at h3
  exact h3

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
