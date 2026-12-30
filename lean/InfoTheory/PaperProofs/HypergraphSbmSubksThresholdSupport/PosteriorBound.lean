import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Model
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Reservoir

/-! Entropy of the labels given the hypergraph is at least the average surprise of a
block given all labels outside the block and an isolated reservoir. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

theorem edgeProb_mem {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (σ : Fin n → Fin q) (e : Finset (Fin n)) :
    0 ≤ edgeProb x y σ e ∧ edgeProb x y σ e ≤ 1 := by
  unfold edgeProb; split_ifs <;> constructor <;> assumption

/-- Joint weights restricted to labelings of a given type. -/
noncomputable def typeSlice (d : ℕ) (x y : ℝ) (G : Hypergraph n) (ν : Fin q → ℕ)
    (σ : Fin n → Fin q) : ℝ :=
  if colorCount σ = ν then jointLaw d x y G σ else 0

theorem typeSlice_nonneg {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    {G : Hypergraph n} (hG : G ⊆ slots n d) (ν : Fin q → ℕ) (σ : Fin n → Fin q) :
    0 ≤ typeSlice d x y G ν σ := by
  unfold typeSlice; split_ifs
  · exact jointLaw_nonneg hx hx1 hy hy1 hG σ
  · exact le_rfl

/-- Comparison of expectations on the support of the joint law. -/
theorem modelExp_mono {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    {F F' : (Fin n → Fin q) → Hypergraph n → ℝ}
    (h : ∀ σ G, G ⊆ slots n d → Balanced σ → 0 < jointLaw d x y G σ → F σ G ≤ F' σ G) :
    modelExp q d x y F ≤ modelExp q d x y F' := by
  rw [modelExp_eq_sum, modelExp_eq_sum]
  refine Finset.sum_le_sum fun G hG => Finset.sum_le_sum fun σ _ => ?_
  have hG' := Finset.mem_powerset.mp hG
  rcases (jointLaw_nonneg hx hx1 hy hy1 hG' σ).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · refine mul_le_mul_of_nonneg_left (h σ G hG' ?_ h0) h0.le
    by_contra hb
    simp [jointLaw, hb] at h0

/-- The average surprise of the blocks `P G` inside `U G`, given the rest of `U G` and the
type of the labeling, is a lower bound for the conditional entropy. -/
theorem labelEntropy_ge {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (U : Hypergraph n → Finset (Fin n)) (P : Hypergraph n → Finset (Finset (Fin n)))
    (hP : ∀ G, ∀ b ∈ P G, b ⊆ U G)
    (hd : ∀ G, ((P G : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id) :
    modelExp q d x y (fun σ G => ∑ b ∈ P G,
      Real.log (agreeMass (typeSlice d x y G (colorCount σ)) (U G \ b) σ /
        agreeMass (typeSlice d x y G (colorCount σ)) (U G) σ)) ≤ labelEntropy n q d x y := by
  rw [modelExp_eq_sum]
  refine Finset.sum_le_sum fun G hG => ?_
  have hG' := Finset.mem_powerset.mp hG
  let T : Finset (Fin q → ℕ) := univ.image fun σ : Fin n → Fin q => colorCount σ
  have hsplit : jointLaw (n := n) (q := q) d x y G =
      fun σ => ∑ ν ∈ T, typeSlice d x y G ν σ := by
    funext σ
    unfold typeSlice
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ (mem_univ σ))]
  have h1 := sum_weightEntropy_le T (x := fun ν σ => typeSlice (d := d) x y G ν σ)
    (fun ν σ => typeSlice_nonneg hx hx1 hy hy1 hG' ν σ)
  rw [← hsplit] at h1
  refine le_trans (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun ν _ =>
    weightEntropy_ge_blocks (fun σ => typeSlice_nonneg hx hx1 hy hy1 hG' ν σ) (U G) (P G)
      (hP G) (hd G))) h1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single_of_mem (colorCount σ) (Finset.mem_image_of_mem _ (mem_univ σ))]
  · simp [typeSlice]
  · intro ν _ hν
    simp [typeSlice, hν.symm]

theorem agreeMass_anti {x : (Fin n → Fin q) → ℝ} (hx : ∀ z, 0 ≤ x z) {T U : Finset (Fin n)}
    (h : T ⊆ U) (σ : Fin n → Fin q) : agreeMass x U σ ≤ agreeMass x T σ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hx z
  intro z hz
  simp only [Finset.mem_filter, mem_univ, true_and] at hz ⊢
  exact fun i hi => hz i (h hi)

/-- Each block surprise is nonnegative on the support. -/
theorem block_log_nonneg {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    {G : Hypergraph n} (hG : G ⊆ slots n d) {σ : Fin n → Fin q}
    (h0 : 0 < jointLaw d x y G σ) (U b : Finset (Fin n)) :
    0 ≤ Real.log (agreeMass (typeSlice d x y G (colorCount σ)) (U \ b) σ /
        agreeMass (typeSlice d x y G (colorCount σ)) U σ) := by
  have hnn := fun z => typeSlice_nonneg hx hx1 hy hy1 hG (colorCount σ) z
  have hpos : 0 < agreeMass (typeSlice d x y G (colorCount σ)) U σ := by
    have h1 : 0 < typeSlice d x y G (colorCount σ) σ := by simpa [typeSlice] using h0
    exact h1.trans_le (Finset.single_le_sum (fun z _ => hnn z) (by simp))
  exact Real.log_nonneg ((one_le_div hpos).mpr (agreeMass_anti hnn Finset.sdiff_subset σ))

/-- Number of monochromatic hyperedges in `G`. -/
def monoCount (σ : Fin n → Fin q) (G : Hypergraph n) : ℕ :=
  (G.filter fun e => Monochromatic σ e).card

theorem mono_slots_card (hd : 1 ≤ d) (σ : Fin n → Fin q) :
    monoCount σ (slots n d) = ∑ r, (colorCount σ r).choose d := by
  unfold monoCount
  have h : (slots n d).filter (fun e => Monochromatic σ e) =
      univ.biUnion fun r => powersetCard d (univ.filter fun v => σ v = r) := by
    ext e
    simp only [slots, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_biUnion, mem_univ]
    constructor
    · rintro ⟨hc, hm⟩
      obtain ⟨u, hu⟩ : e.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨σ u, fun v hv => by simpa using hm v hv u hu, hc⟩
    · rintro ⟨r, hs, hc⟩
      refine ⟨hc, fun u hu v hv => ?_⟩
      have h1 := hs hu; have h2 := hs hv
      simp only [Finset.mem_filter, mem_univ, true_and] at h1 h2
      rw [h1, h2]
  rw [h, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun r _ => Finset.card_powersetCard _ _
  · intro r _ s _ hrs
    change Disjoint (powersetCard d (univ.filter fun v => σ v = r))
      (powersetCard d (univ.filter fun v => σ v = s))
    rw [Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_powersetCard] at he he'
    obtain ⟨u, hu⟩ : e.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := he.1 hu; have h2 := he'.1 hu
    simp only [Finset.mem_filter, mem_univ, true_and] at h1 h2
    exact hrs (h1.symm.trans h2)

/-- The likelihood depends on the labels only through the type and the number of
monochromatic present hyperedges. -/
theorem condLaw_eq {x y : ℝ} (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (hd : 1 ≤ d)
    {G : Hypergraph n} (hG : G ⊆ slots n d) (σ : Fin n → Fin q) :
    condLaw d x y σ G =
      ((1 - x) ^ (∑ r, (colorCount σ r).choose d) *
        (1 - y) ^ ((slots n d).card - ∑ r, (colorCount σ r).choose d) *
        (y / (1 - y)) ^ G.card) * (x * (1 - y) / (y * (1 - x))) ^ monoCount σ G := by
  have hx1' : (1 : ℝ) - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hy1' : (1 : ℝ) - y ≠ 0 := (sub_pos.mpr hy1).ne'
  have hpe (e : Finset (Fin n)) : 1 - edgeProb x y σ e ≠ 0 := by
    unfold edgeProb; split_ifs <;> assumption
  have h1 : condLaw d x y σ G = (∏ e ∈ slots n d, (1 - edgeProb x y σ e)) *
      ∏ e ∈ G, (edgeProb x y σ e / (1 - edgeProb x y σ e)) := by
    unfold condLaw edgeWeight
    rw [← Finset.prod_sdiff hG, Finset.prod_div_distrib, mul_assoc,
      mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun e _ => hpe e), mul_comm]
  have h2 : ∏ e ∈ slots n d, (1 - edgeProb x y σ e) =
      (1 - x) ^ (∑ r, (colorCount σ r).choose d) *
        (1 - y) ^ ((slots n d).card - ∑ r, (colorCount σ r).choose d) := by
    rw [← mono_slots_card hd σ]
    have : ∀ e ∈ slots n d, 1 - edgeProb x y σ e =
        if Monochromatic σ e then 1 - x else 1 - y := by
      intro e _; unfold edgeProb; split_ifs <;> rfl
    rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    have := Finset.card_filter_add_card_filter_not (s := slots n d) (fun e => Monochromatic σ e)
    unfold monoCount
    omega
  have h3 : ∏ e ∈ G, (edgeProb x y σ e / (1 - edgeProb x y σ e)) =
      (y / (1 - y)) ^ G.card * (x * (1 - y) / (y * (1 - x))) ^ monoCount σ G := by
    have : ∀ e ∈ G, edgeProb x y σ e / (1 - edgeProb x y σ e) =
        (y / (1 - y)) * if Monochromatic σ e then x * (1 - y) / (y * (1 - x)) else 1 := by
      intro e _; unfold edgeProb
      split_ifs
      · field_simp
      · rw [mul_one]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  rw [h1, h2, h3]; ring

/-- Number of hyperedges at `v` whose other vertices all have label `r`. -/
def profile (σ : Fin n → Fin q) (G : Hypergraph n) (v : Fin n) (r : Fin q) : ℕ :=
  (G.filter fun e => v ∈ e ∧ ∀ u ∈ e, u ≠ v → σ u = r).card

/-- The isolated vertices of `G` inside `R`. -/
def isolated (R : Finset (Fin n)) (G : Hypergraph n) : Finset (Fin n) :=
  R.filter fun w => ∀ e ∈ G, w ∉ e

private theorem monoCount_recolor (hd : 2 ≤ d) {G : Hypergraph n} (hG : G ⊆ slots n d)
    {R : Finset (Fin n)} {σ z : Fin n → Fin q} {v : Fin n} {r : Fin q}
    (hz : ∀ i ∈ univ \ isolated R G, z i = recolor σ {v} r i) :
    monoCount z G = (G.filter fun e => v ∉ e ∧ Monochromatic σ e).card + profile σ G v r := by
  have hU : ∀ e ∈ G, ∀ u ∈ e, u ∈ univ \ isolated R G := by
    intro e he u hu
    simp only [isolated, Finset.mem_sdiff, mem_univ, true_and, Finset.mem_filter, not_and,
      not_forall]
    exact fun _ => ⟨e, he, fun h => h hu⟩
  unfold monoCount profile
  rw [← Finset.card_filter_add_card_filter_not (s := G.filter fun e => Monochromatic z e)
    (fun e => v ∉ e), Finset.filter_filter, Finset.filter_filter]
  congr 2
  · apply Finset.filter_congr
    intro e he
    have hval (hv : v ∉ e) : ∀ u ∈ e, z u = σ u := by
      intro u hu
      rw [hz u (hU e he u hu), recolor, if_neg]
      simp only [Finset.mem_singleton]
      exact fun h => hv (h ▸ hu)
    constructor
    · rintro ⟨hm, hv⟩
      exact ⟨hv, fun u hu w hw => by rw [← hval hv u hu, ← hval hv w hw]; exact hm u hu w hw⟩
    · rintro ⟨hv, hm⟩
      exact ⟨fun u hu w hw => by rw [hval hv u hu, hval hv w hw]; exact hm u hu w hw, hv⟩
  · apply Finset.filter_congr
    intro e he
    have hzv (hv : v ∈ e) : z v = r := by
      rw [hz v (hU e he v hv), recolor, if_pos (Finset.mem_singleton_self v)]
    have hval : ∀ u ∈ e, u ≠ v → z u = σ u := by
      intro u hu huv
      rw [hz u (hU e he u hu), recolor, if_neg (by simpa using huv)]
    rw [not_not]
    constructor
    · rintro ⟨hm, hv⟩
      exact ⟨hv, fun u hu huv => by rw [← hval u hu huv, hm u hu v hv, hzv hv]⟩
    · rintro ⟨hv, hm⟩
      have hr : ∀ u ∈ e, z u = r := by
        intro u hu
        by_cases huv : u = v
        · rw [huv, hzv hv]
        · rw [hval u hu huv, hm u hu huv]
      exact ⟨fun u hu w hw => by rw [hr u hu, hr w hw], hv⟩

/-- Reservoir counts that are nearly equal, with slack for a block of size `j`. -/
def ReservoirGood (R : Finset (Fin n)) (c : ℝ) (j : ℕ) (σ : Fin n → Fin q)
    (G : Hypergraph n) : Prop :=
  ∀ r t, j ≤ ((isolated R G).filter fun w => σ w = r).card ∧
    c * ((((isolated R G).filter fun w => σ w = t).card : ℝ) + j) ≤
      (((isolated R G).filter fun w => σ w = r).card : ℝ) - j

theorem outerCount_isolated (R : Finset (Fin n)) (G : Hypergraph n) (σ : Fin n → Fin q)
    (r : Fin q) : outerCount (univ \ isolated R G) σ r =
      ((isolated R G).filter fun w => σ w = r).card := by
  unfold outerCount
  congr 1
  ext w
  simp

/-- Single-vertex posterior bound: up to the factor `c`, the surprise of `σ v` is the one of
the local posterior with weights `ρ ^ profile`. -/
theorem vertex_log_ge {x y : ℝ} (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1)
    (hd : 2 ≤ d) {G : Hypergraph n} (hG : G ⊆ slots n d) {σ : Fin n → Fin q}
    (h0 : 0 < jointLaw d x y G σ) {R : Finset (Fin n)} {v : Fin n} (hv : v ∉ R) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hgood : ReservoirGood R c 1 σ G) :
    Real.log c + Real.log ((∑ r, (x * (1 - y) / (y * (1 - x))) ^ profile σ G v r) /
        (x * (1 - y) / (y * (1 - x))) ^ profile σ G v (σ v)) ≤
      Real.log (agreeMass (typeSlice d x y G (colorCount σ)) ((univ \ isolated R G) \ {v}) σ /
        agreeMass (typeSlice d x y G (colorCount σ)) (univ \ isolated R G) σ) := by
  set ρ := x * (1 - y) / (y * (1 - x)) with hρdef
  have hρ : 0 < ρ := by
    have := sub_pos.mpr hx1; have := sub_pos.mpr hy1; positivity
  have hbal : Balanced σ := by
    by_contra h; simp [jointLaw, h] at h0
  set U := univ \ isolated R G
  have hvU : ({v} : Finset (Fin n)) ⊆ U := by
    intro w hw
    rw [Finset.mem_singleton] at hw
    simp only [U, isolated, Finset.mem_sdiff, mem_univ, true_and, Finset.mem_filter, not_and]
    exact fun h => absurd (hw ▸ h) hv
  set K := (1 - x) ^ (∑ r, (colorCount σ r).choose d) *
        (1 - y) ^ ((slots n d).card - ∑ r, (colorCount σ r).choose d) *
        (y / (1 - y)) ^ G.card with hK
  have hKpos : 0 < K := by
    have := sub_pos.mpr hx1; have := sub_pos.mpr hy1; positivity
  set μ0 := (G.filter fun e => v ∉ e ∧ Monochromatic σ e).card
  have hΩ : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨σ, by simp [balancedLabelings, hbal]⟩
  let ω : Fin q → ℝ := fun r =>
    K * ρ ^ (μ0 + profile σ G v r) / (balancedLabelings n q).card
  have hω (r : Fin q) : 0 < ω r := by simp only [ω]; positivity
  have h := block_ratio_ge (x := typeSlice d x y G (colorCount σ))
    (fun z => typeSlice_nonneg hx.le hx1.le hy.le hy1.le hG _ z) (ν := colorCount σ)
    (W := outerCount U σ) (b := {v}) hvU (Finset.singleton_nonempty v) (y := σ) (t := σ v)
    (by simp) (fun s => inner_add_outer U σ s) (fun z hz r => by
      unfold typeSlice at hz
      split_ifs at hz with h1
      · rw [h1]
      · exact absurd rfl hz) (ω := ω) (fun r => (hω r).le) (fun r z hz => by
      simp only [completions, Finset.mem_filter, mem_univ, true_and] at hz
      have hcol : colorCount z = colorCount σ := funext hz.2
      have hzbal : Balanced z := fun r r' => by
        have := hbal r r'
        have e1 : ∀ s, classSize z s = classSize σ s := fun s => hz.2 s
        rw [e1, e1]; exact this
      unfold typeSlice jointLaw
      rw [if_pos hcol, if_pos hzbal, condLaw_eq hx1 hy hy1 (by omega) hG, hcol,
        monoCount_recolor hd hG hz.1])
    (by simpa [typeSlice] using h0) hc0.le hc1
    (fun r => by
      rw [Finset.card_singleton, outerCount_isolated]; exact (hgood r r).1)
    (fun r => by
      rw [Finset.card_singleton, outerCount_isolated, outerCount_isolated]
      exact_mod_cast (hgood r (σ v)).2)
  rw [Finset.card_singleton, pow_one] at h
  have hratio : (∑ r, ω r) / ω (σ v) =
      (∑ r, ρ ^ profile σ G v r) / ρ ^ profile σ G v (σ v) := by
    have : ∑ r, ω r = K * ρ ^ μ0 / (balancedLabelings n q).card *
        ∑ r, ρ ^ profile σ G v r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by simp only [ω, pow_add]; ring
    rw [this]
    simp only [ω, pow_add]
    field_simp
  rw [hratio] at h
  have hsum : 0 < ∑ r, ρ ^ profile σ G v r :=
    Finset.sum_pos (fun r _ => pow_pos hρ _) ⟨σ v, mem_univ _⟩
  rw [← Real.log_mul hc0.ne' (by positivity)]
  exact Real.log_le_log (by positivity) h

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
