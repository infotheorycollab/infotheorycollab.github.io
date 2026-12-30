import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Criterion
import Mathlib.Logic.Relation

/-! Connected components of a hypergraph and the entropy of a colored component structure. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

/-- Two vertices share a hyperedge. -/
def Adjacent (G : Hypergraph n) (u v : Fin n) : Prop := ∃ e ∈ G, u ∈ e ∧ v ∈ e

/-- The connected component of `v`. -/
noncomputable def component (G : Hypergraph n) (v : Fin n) : Finset (Fin n) := by
  classical exact univ.filter fun w => Relation.ReflTransGen (Adjacent G) v w

theorem mem_component {G : Hypergraph n} {v w : Fin n} :
    w ∈ component G v ↔ Relation.ReflTransGen (Adjacent G) v w := by
  simp [component]

theorem self_mem_component (G : Hypergraph n) (v : Fin n) : v ∈ component G v :=
  mem_component.mpr Relation.ReflTransGen.refl

instance adjacent_symm (G : Hypergraph n) : Std.Symm (Adjacent G) where
  symm := fun _ _ ⟨e, he, hu, hv⟩ => ⟨e, he, hv, hu⟩

theorem component_eq {G : Hypergraph n} {v w : Fin n} (h : w ∈ component G v) :
    component G w = component G v := by
  rw [mem_component] at h
  have h' := Std.Symm.symm (r := Relation.ReflTransGen (Adjacent G)) _ _ h
  ext z
  rw [mem_component, mem_component]
  exact ⟨fun hz => h.trans hz, fun hz => h'.trans hz⟩

theorem component_disjoint {G : Hypergraph n} {v w : Fin n}
    (h : component G v ≠ component G w) : Disjoint (component G v) (component G w) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  exact h ((component_eq hz).symm.trans (component_eq hz'))

theorem component_const {G : Hypergraph n} {σ : Fin n → Fin q}
    (h : ∀ e ∈ G, Monochromatic σ e) {v w : Fin n} (hw : w ∈ component G v) : σ w = σ v := by
  rw [mem_component] at hw
  induction hw with
  | refl => rfl
  | tail _ hab ih =>
    obtain ⟨e, he, hu, hv⟩ := hab
    rw [← ih]; exact h e he _ hv _ hu

theorem edge_subset_component {G : Hypergraph n} {e : Finset (Fin n)} (he : e ∈ G) {u : Fin n}
    (hu : u ∈ e) : e ⊆ component G u := fun _ hv =>
  mem_component.mpr (Relation.ReflTransGen.single ⟨e, he, hu, hv⟩)

theorem component_isolated {G : Hypergraph n} {w v : Fin n} (hw : ∀ e ∈ G, w ∉ e)
    (h : w ∈ component G v) : v = w := by
  rw [mem_component] at h
  rcases Relation.ReflTransGen.cases_tail h with h1 | ⟨u, _, e, he, _, hwe⟩
  · exact h1.symm
  · exact absurd hwe (hw e he)

/-- Reciprocal component size. -/
noncomputable def invSize (G : Hypergraph n) (v : Fin n) : ℝ := 1 / ((component G v).card : ℝ)

theorem component_card_pos (G : Hypergraph n) (v : Fin n) : 0 < (component G v).card :=
  Finset.card_pos.mpr ⟨v, self_mem_component G v⟩

/-- A union of components has as many components as the sum of reciprocal sizes. -/
theorem card_image_component (G : Hypergraph n) (S : Finset (Fin n))
    (hS : ∀ v ∈ S, component G v ⊆ S) :
    ((S.image (component G)).card : ℝ) = ∑ v ∈ S, invSize G v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := component G) (t := S.image (component G))
    (fun v hv => Finset.mem_image_of_mem _ hv), Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
  have h1 : S.filter (fun w => component G w = component G v) = component G v := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, h⟩; rw [← h]; exact self_mem_component G w
    · intro h; exact ⟨hS v hv h, component_eq h⟩
  rw [h1, Finset.sum_congr rfl fun w hw => by rw [invSize, component_eq hw], Finset.sum_const,
    nsmul_eq_mul]
  have := component_card_pos G v
  field_simp

/-- Likelihood with no background: it only depends on the type when all edges are
monochromatic. -/
theorem condLaw_zero_eq (hd : 1 ≤ d) (x : ℝ) {G : Hypergraph n} (hG : G ⊆ slots n d)
    {σ : Fin n → Fin q} (h : ∀ e ∈ G, Monochromatic σ e) :
    condLaw d x 0 σ G = x ^ G.card * (1 - x) ^ (∑ r, (colorCount σ r).choose d - G.card) := by
  unfold condLaw edgeWeight
  have h1 : ∏ e ∈ G, edgeProb x 0 σ e = x ^ G.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he => by rw [edgeProb, if_pos (h e he)]
  have h2 : ∀ e ∈ slots n d \ G, 1 - edgeProb x 0 σ e = if Monochromatic σ e then 1 - x else 1 := by
    intro e _; unfold edgeProb; split_ifs <;> simp
  rw [h1, Finset.prod_congr rfl h2, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]
  congr 2
  have h3 : (slots n d \ G).filter (fun e => Monochromatic σ e) =
      ((slots n d).filter fun e => Monochromatic σ e) \ G := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  have h4 : G ⊆ (slots n d).filter fun e => Monochromatic σ e :=
    fun e he => Finset.mem_filter.mpr ⟨hG he, h e he⟩
  rw [h3, Finset.card_sdiff_of_subset h4, ← mono_slots_card hd]
  rfl

theorem mono_of_jointLaw_pos {x : ℝ} {G : Hypergraph n} {σ : Fin n → Fin q}
    (h : 0 < jointLaw d x 0 G σ) : Balanced σ ∧ ∀ e ∈ G, Monochromatic σ e := by
  have hb : Balanced σ := by
    by_contra hb; simp [jointLaw, hb] at h
  refine ⟨hb, fun e he => ?_⟩
  by_contra hm
  have : condLaw d x 0 σ G = 0 := by
    unfold condLaw edgeWeight
    rw [Finset.prod_eq_zero he (by rw [edgeProb, if_neg hm]), zero_mul]
  rw [jointLaw, if_pos hb, this, zero_div] at h
  exact lt_irrefl _ h

/-- Ratio bound for a component given the labels outside it and the reservoir. -/
theorem component_ratio_ge (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {G : Hypergraph n} (hG : G ⊆ slots n d) {σ : Fin n → Fin q} (h0 : 0 < jointLaw d x 0 G σ)
    {R : Finset (Fin n)} {v : Fin n} (hv : v ∉ isolated R G) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {j : ℕ} (hj : (component G v).card ≤ j) (hgood : ReservoirGood R c j σ G) :
    c ^ (component G v).card * q ≤
      agreeMass (typeSlice d x 0 G (colorCount σ)) ((univ \ isolated R G) \ component G v) σ /
        agreeMass (typeSlice d x 0 G (colorCount σ)) (univ \ isolated R G) σ := by
  obtain ⟨hbal, hmono⟩ := mono_of_jointLaw_pos h0
  set U := univ \ isolated R G
  set b := component G v
  have hbU : b ⊆ U := by
    intro w hw
    simp only [U, Finset.mem_sdiff, mem_univ, true_and]
    intro hwi
    have hwi' := (Finset.mem_filter.mp hwi).2
    exact hv (component_isolated hwi' hw ▸ hwi)
  have hU : ∀ e ∈ G, ∀ u ∈ e, u ∈ U := by
    intro e he u hu
    simp only [U, isolated, Finset.mem_sdiff, mem_univ, true_and, Finset.mem_filter, not_and,
      not_forall]
    exact fun _ => ⟨e, he, fun h => h hu⟩
  set W0 := x ^ G.card * (1 - x) ^ (∑ r, (colorCount σ r).choose d - G.card) /
    (balancedLabelings n q).card with hW0
  have hΩ : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨σ, by simp [balancedLabelings, hbal]⟩
  have hW0pos : 0 < W0 := by have := sub_pos.mpr hx1; positivity
  have hjc : (b.card : ℝ) ≤ j := by exact_mod_cast hj
  have h := block_ratio_ge (x := typeSlice d x 0 G (colorCount σ))
    (fun z => typeSlice_nonneg hx.le hx1.le le_rfl zero_le_one hG _ z) (ν := colorCount σ)
    (W := outerCount U σ) (b := b) hbU ⟨v, self_mem_component G v⟩ (y := σ) (t := σ v)
    (fun i hi => component_const hmono hi) (fun s => inner_add_outer U σ s) (fun z hz r => by
      unfold typeSlice at hz
      split_ifs at hz with h1
      · rw [h1]
      · exact absurd rfl hz) (ω := fun _ => W0) (fun _ => hW0pos.le) (fun r z hz => by
      simp only [completions, Finset.mem_filter, mem_univ, true_and] at hz
      have hcol : colorCount z = colorCount σ := funext hz.2
      have hzbal : Balanced z := fun r r' => by
        have := hbal r r'
        have e1 : ∀ s, classSize z s = classSize σ s := fun s => hz.2 s
        rw [e1, e1]; exact this
      have hzmono : ∀ e ∈ G, Monochromatic z e := by
        intro e he u hu w hw
        rw [hz.1 u (hU e he u hu), hz.1 w (hU e he w hw)]
        have hwu : w ∈ component G u := edge_subset_component he hu hw
        unfold recolor
        by_cases hub : u ∈ b
        · have hwb : w ∈ b := by
            have : component G u = b := component_eq hub
            rw [← this]; exact hwu
          rw [if_pos hub, if_pos hwb]
        · have hwb : w ∉ b := by
            intro hwb
            apply hub
            have : component G w = component G u := component_eq hwu
            have h' : component G w = b := component_eq hwb
            rw [← h', this]; exact self_mem_component G u
          rw [if_neg hub, if_neg hwb]
          exact hmono e he u hu w hw
      unfold typeSlice jointLaw
      rw [if_pos hcol, if_pos hzbal, condLaw_zero_eq hd x hG hzmono, hcol])
    (by simpa [typeSlice] using h0) hc0 hc1
    (fun r => by rw [outerCount_isolated]; exact hj.trans (hgood r r).1)
    (fun r => by
      rw [outerCount_isolated, outerCount_isolated]
      have h1 := (hgood r (σ v)).2
      have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hjc
        (((isolated R G).filter fun w => σ w = σ v).card : ℝ)) hc0
      rw [add_comm (b.card : ℝ), add_comm (j : ℝ)] at h2
      linarith)
  have hs : (∑ _r : Fin q, W0) / W0 = q := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rwa [hs] at h

/-- Lower bound: small components away from the reservoir each carry `log q`. -/
theorem component_entropy_ge (hq : 0 < q) (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (R : Finset (Fin n)) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (j : ℕ) :
    modelExp q d x 0 (fun σ G => open Classical in
      (n : ℝ) * Real.log c + Real.log q * ((∑ v with (component G v).card ≤ j, invSize G v) -
        R.card) - n * Real.log q * if ReservoirGood R c j σ G then 0 else 1) ≤
      labelEntropy n q d x 0 := by
  classical
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlogc : Real.log c ≤ 0 := Real.log_nonpos hc0.le hc1
  let S' (G : Hypergraph n) : Finset (Fin n) :=
    univ.filter fun v => (component G v).card ≤ j ∧ v ∉ isolated R G
  have hS'cl (G : Hypergraph n) : ∀ v ∈ S' G, component G v ⊆ S' G := by
    intro v hv w hw
    simp only [S', Finset.mem_filter, mem_univ, true_and] at hv ⊢
    refine ⟨by rw [component_eq hw]; exact hv.1, fun hwi => hv.2 ?_⟩
    have hwi' := (Finset.mem_filter.mp hwi).2
    exact component_isolated hwi' hw ▸ hwi
  refine le_trans (modelExp_mono hx.le hx1.le le_rfl zero_le_one fun σ G hG hσ h0 => ?_)
    (labelEntropy_ge hx.le hx1.le le_rfl zero_le_one (fun G => univ \ isolated R G)
      (fun G => (S' G).image (component G)) (fun G b hb => ?_) (fun G => ?_))
  · -- pointwise bound
    have hinv0 (v) : 0 ≤ invSize G v := by unfold invSize; positivity
    have hinv1 (v) : invSize G v ≤ 1 := by
      unfold invSize
      rw [div_le_one (by exact_mod_cast component_card_pos G v)]
      exact_mod_cast component_card_pos G v
    have hcount : (∑ v with (component G v).card ≤ j, invSize G v) - R.card ≤
        (((S' G).image (component G)).card : ℝ) := by
      rw [card_image_component G _ (hS'cl G), sub_le_iff_le_add]
      have h1 : (univ.filter fun v => (component G v).card ≤ j) ⊆ S' G ∪ R := by
        intro v hv
        simp only [Finset.mem_filter, mem_univ, true_and] at hv
        by_cases hvi : v ∈ isolated R G
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp hvi).1
        · exact Finset.mem_union_left _ (by simp [S', hv, hvi])
      calc _ ≤ ∑ v ∈ S' G ∪ R, invSize G v :=
            Finset.sum_le_sum_of_subset_of_nonneg h1 fun v _ _ => hinv0 v
        _ ≤ ∑ v ∈ S' G, invSize G v + ∑ v ∈ R, invSize G v := by
            rw [← Finset.sum_union_inter]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => hinv0 v)
        _ ≤ _ := by
            refine add_le_add le_rfl ?_
            calc _ ≤ ∑ _v ∈ R, (1 : ℝ) := Finset.sum_le_sum fun v _ => hinv1 v
              _ = _ := by simp
    have hPn : (((S' G).image (component G)).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_image_le.trans (Finset.card_le_univ _)).trans_eq (by simp)
    by_cases hg : ReservoirGood R c j σ G
    · rw [if_pos hg, mul_zero, sub_zero]
      have hterm : ∀ b ∈ (S' G).image (component G), (b.card : ℝ) * Real.log c + Real.log q ≤
          Real.log (agreeMass (typeSlice d x 0 G (colorCount σ)) ((univ \ isolated R G) \ b) σ /
            agreeMass (typeSlice d x 0 G (colorCount σ)) (univ \ isolated R G) σ) := by
        intro b hb
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        simp only [S', Finset.mem_filter, mem_univ, true_and] at hv
        have h := component_ratio_ge hd hx hx1 hG h0 hv.2 hc0.le hc1 hv.1 hg
        have hq' : (0 : ℝ) < q := by exact_mod_cast hq
        rw [← Real.log_pow, ← Real.log_mul (by positivity) hq'.ne']
        exact Real.log_le_log (by positivity) h
      refine le_trans ?_ (Finset.sum_le_sum hterm)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have hsum : ∑ b ∈ (S' G).image (component G), (b.card : ℝ) ≤ n := by
        have hdis : (((S' G).image (component G) : Finset (Finset (Fin n))) :
            Set (Finset (Fin n))).PairwiseDisjoint id := by
          intro b hb b' hb' hne
          simp only [Finset.coe_image, Set.mem_image] at hb hb'
          obtain ⟨v, -, rfl⟩ := hb
          obtain ⟨w, -, rfl⟩ := hb'
          exact component_disjoint hne
        have := Finset.card_biUnion (s := (S' G).image (component G)) (t := id) hdis
        have h2 := Finset.card_le_univ (((S' G).image (component G)).biUnion id)
        rw [this, Fintype.card_fin] at h2
        exact_mod_cast h2
      have h3 := mul_le_mul_of_nonpos_right hsum hlogc
      have h4 := mul_le_mul_of_nonneg_left hcount hlogq
      linarith
    · rw [if_neg hg, mul_one]
      refine le_trans ?_ (Finset.sum_nonneg fun b _ =>
        block_log_nonneg hx.le hx1.le le_rfl zero_le_one hG h0 _ b)
      have h4 := mul_le_mul_of_nonneg_left (hcount.trans hPn) hlogq
      have h5 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) hlogc
      linarith
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    intro w hw
    have := (Finset.mem_filter.mp (hS'cl G v hv hw)).2.2
    simp [this]
  · intro b hb b' hb' hne
    simp only [Finset.coe_image, Set.mem_image] at hb hb'
    obtain ⟨v, -, rfl⟩ := hb
    obtain ⟨w, -, rfl⟩ := hb'
    exact component_disjoint hne

/-- Upper bound: at most `log q` per component. -/
theorem component_entropy_le (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    labelEntropy n q d x 0 ≤ modelExp q d x 0
      (fun (_ : Fin n → Fin q) G => Real.log q * ∑ v, invSize G v) := by
  classical
  rw [modelExp_eq_sum]
  refine Finset.sum_le_sum fun G hG => ?_
  have hG' := Finset.mem_powerset.mp hG
  have hJ := fun σ => jointLaw_nonneg (q := q) hx hx1 le_rfl zero_le_one hG' σ
  let T : Finset (Fin n → Fin q) := univ.filter fun σ => ∀ e ∈ G, Monochromatic σ e
  have hT : T.Nonempty := ⟨fun _ => ⟨0, hq⟩,
    Finset.mem_filter.mpr ⟨mem_univ _, fun _ _ _ _ _ _ => rfl⟩⟩
  have h1 := weightEntropy_le_log_card hJ T hT fun σ hσ => by
    by_contra hne
    exact hσ (by
      simpa [T] using (mono_of_jointLaw_pos (lt_of_le_of_ne (hJ σ) (Ne.symm hne))).2)
  refine h1.trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun σ _ => hJ σ)
  let I := (univ : Finset (Fin n)).image (component G)
  have hcard : T.card ≤ q ^ I.card := by
    let rep (C : I) : Fin n := (Finset.mem_image.mp C.2).choose
    have hrep (C : I) : component G (rep C) = C.1 := (Finset.mem_image.mp C.2).choose_spec.2
    calc T.card ≤ (univ : Finset (I → Fin q)).card := by
          refine Finset.card_le_card_of_injOn (fun σ C => σ (rep C)) (fun _ _ => by simp) ?_
          intro σ hσ τ hτ hst
          have hσ' : ∀ e ∈ G, Monochromatic σ e := by simpa [T] using hσ
          have hτ' : ∀ e ∈ G, Monochromatic τ e := by simpa [T] using hτ
          funext v
          let C : I := ⟨component G v, Finset.mem_image_of_mem _ (mem_univ v)⟩
          have hmem : v ∈ component G (rep C) := by rw [hrep C]; exact self_mem_component G v
          have h2 := congrFun hst C
          simp only at h2
          rw [component_const hσ' hmem, component_const hτ' hmem, h2]
      _ = _ := by simp
  have h3 := card_image_component G univ fun _ _ => Finset.subset_univ _
  rw [← h3, mul_comm, ← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hT.card_pos) (by exact_mod_cast hcard)

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
