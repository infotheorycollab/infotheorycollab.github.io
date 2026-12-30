import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Basic

/-!
# Local codes and Lemma 4 (cap matching and axis structure)

`IsLocalCode V` is hypothesis (V-hyp) of the paper: every `v ∈ V` has `⟪v,v⟫ = 3` and distinct
`v, w ∈ V` have `⟪v,w⟫ ∈ [-3,-1] ∪ {1}`.
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hypothesis (V-hyp) of the paper. -/
def IsLocalCode (V : Finset E) : Prop :=
  (∀ v ∈ V, ⟪v, v⟫ = 3) ∧
    ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ⟪v, w⟫ ∈ Set.Icc (-3 : ℝ) (-1) ∪ {1}

/-- A positive clique of `V`: a subset whose distinct pairs all have inner product `1`. -/
def IsPosClique (V Q : Finset E) : Prop :=
  Q ⊆ V ∧ ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w → ⟪v, w⟫ = 1

/-- Every positive clique of `V` has at most `h` elements (i.e. the maximum positive clique
size of `V` is at most `h`). -/
def CliqueLe (V : Finset E) (h : ℕ) : Prop :=
  ∀ Q, IsPosClique V Q → Q.card ≤ h

namespace IsLocalCode

variable {V : Finset E}

theorem norm3 (hV : IsLocalCode V) {v : E} (hv : v ∈ V) : ⟪v, v⟫ = 3 := hV.1 v hv

theorem cases (hV : IsLocalCode V) {v w : E} (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w) :
    ⟪v, w⟫ ≤ -1 ∨ ⟪v, w⟫ = 1 := by
  rcases hV.2 v hv w hw hvw with h | h
  · exact Or.inl h.2
  · exact Or.inr h

theorem ge (hV : IsLocalCode V) {v w : E} (hv : v ∈ V) (hw : w ∈ V) : -3 ≤ ⟪v, w⟫ := by
  have h0 : 0 ≤ ⟪v + w, v + w⟫ := real_inner_self_nonneg
  have : ⟪v + w, v + w⟫ = ⟪v, v⟫ + 2 * ⟪v, w⟫ + ⟪w, w⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_comm v w]; ring
  rw [this, hV.norm3 hv, hV.norm3 hw] at h0
  linarith

theorem le_one (hV : IsLocalCode V) {v w : E} (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w) :
    ⟪v, w⟫ ≤ 1 := by
  rcases hV.cases hv hw hvw with h | h <;> linarith

theorem ne_zero (hV : IsLocalCode V) {v : E} (hv : v ∈ V) : v ≠ 0 := by
  intro h; have := hV.norm3 hv; rw [h, inner_zero_left] at this; norm_num at this

theorem subset (hV : IsLocalCode V) {W : Finset E} (hW : W ⊆ V) : IsLocalCode W :=
  ⟨fun v hv => hV.1 v (hW hv), fun v hv w hw h => hV.2 v (hW hv) w (hW hw) h⟩

end IsLocalCode

/-- Expansion used repeatedly. -/
theorem ip_sub_sub (x y z w : E) :
    ⟪x - y, z - w⟫ = ⟪x, z⟫ - ⟪x, w⟫ - ⟪y, z⟫ + ⟪y, w⟫ := by
  simp only [inner_sub_left, inner_sub_right]; ring

/-- If `⟪u,u⟫ ≤ 0` then `u = 0`. -/
theorem eq_zero_of_ip_self_le {u : E} (h : ⟪u, u⟫ ≤ 0) : u = 0 := by
  have h0 : 0 ≤ ⟪u, u⟫ := real_inner_self_nonneg
  exact inner_self_eq_zero.1 (le_antisymm h h0)

/-- **Lemma 4(1)**, pointwise form: a negative pair inside the cap `⟪·,a⟫ ≥ 1` has inner product
exactly `-1`, both points lie on the boundary `⟪·,a⟫ = 1`, and `v + w = 2a`. -/
theorem cap_neg_pair {a v w : E} (ha : ⟪a, a⟫ = 1) (hv : ⟪v, v⟫ = 3) (hw : ⟪w, w⟫ = 3)
    (hva : 1 ≤ ⟪v, a⟫) (hwa : 1 ≤ ⟪w, a⟫) (hvw : ⟪v, w⟫ ≤ -1) :
    ⟪v, w⟫ = -1 ∧ ⟪v, a⟫ = 1 ∧ ⟪w, a⟫ = 1 ∧ v + w = (2 : ℝ) • a := by
  have hexp : ⟪v + w - (2 : ℝ) • a, v + w - (2 : ℝ) • a⟫ =
      ⟪v, v⟫ + ⟪w, w⟫ + 2 * ⟪v, w⟫ - 4 * ⟪v, a⟫ - 4 * ⟪w, a⟫ + 4 * ⟪a, a⟫ := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v w, real_inner_comm v a,
      real_inner_comm w a]
    ring
  have h0 : 0 ≤ ⟪v + w - (2 : ℝ) • a, v + w - (2 : ℝ) • a⟫ := real_inner_self_nonneg
  rw [hexp, hv, hw, ha] at h0
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have : ⟪v + w - (2 : ℝ) • a, v + w - (2 : ℝ) • a⟫ ≤ 0 := by
    rw [hexp, hv, hw, ha]; linarith
  exact sub_eq_zero.1 (eq_zero_of_ip_self_le this)

/-- **Lemma 4(1)**, cardinality form: a cap `S ⊆ V` (all `⟪v,a⟫ ≥ 1`) has `|S| ≤ 2h` when the
maximum positive clique size of `V` is at most `h`. -/
theorem cap_card_le_two_h [DecidableEq E] {V S : Finset E} (hV : IsLocalCode V) (hS : S ⊆ V)
    {a : E} (ha : ⟪a, a⟫ = 1) (hcap : ∀ v ∈ S, 1 ≤ ⟪v, a⟫) {h : ℕ} (hh : CliqueLe V h) :
    S.card ≤ 2 * h := by
  have hf : ∀ v : E, (2 : ℝ) • a - ((2 : ℝ) • a - v) = v := fun v => by abel
  have hfix : ∀ v ∈ S, (2 : ℝ) • a - v ≠ v := by
    intro v hv heq
    have h2 : v = a := by
      have : (2 : ℝ) • v = (2 : ℝ) • a :=
        calc (2 : ℝ) • v = v + v := two_smul ℝ v
          _ = ((2 : ℝ) • a - v) + v := by rw [heq]
          _ = (2 : ℝ) • a := sub_add_cancel _ _
      exact smul_right_injective E (two_ne_zero) this
    have := hV.norm3 (hS hv); rw [h2, ha] at this; norm_num at this
  obtain ⟨K, hKS, hKf, hSK⟩ := exists_transversal S (fun v => (2 : ℝ) • a - v) hf hfix
  have hK : IsPosClique V K := by
    refine ⟨hKS.trans hS, fun k hk k' hk' hne => ?_⟩
    rcases hV.cases (hS (hKS hk)) (hS (hKS hk')) hne with hneg | hpos
    · exfalso
      obtain ⟨-, -, -, hsum⟩ := cap_neg_pair ha (hV.norm3 (hS (hKS hk)))
        (hV.norm3 (hS (hKS hk'))) (hcap k (hKS hk)) (hcap k' (hKS hk')) hneg
      apply hKf k hk
      have : (2 : ℝ) • a - k = k' := by rw [← hsum]; abel
      rw [this]; exact hk'
    · exact hpos
  have hcard : S.card ≤ K.card + K.card := by
    rw [hSK]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have := hh K hK
  omega

/-- **Lemma 4(2)**, first part: if a cap `S ⊆ V` contains a negative pair, then every point of
`S` satisfies `⟪z,a⟫ = 1`. -/
theorem cap_ip_eq_one {V S : Finset E} (hV : IsLocalCode V) (hS : S ⊆ V) {a : E}
    (ha : ⟪a, a⟫ = 1) (hcap : ∀ v ∈ S, 1 ≤ ⟪v, a⟫) {v₀ w₀ : E} (hv₀ : v₀ ∈ S) (hw₀ : w₀ ∈ S)
    (hne : v₀ ≠ w₀) (hneg : ⟪v₀, w₀⟫ ≤ -1) : ∀ z ∈ S, ⟪z, a⟫ = 1 := by
  obtain ⟨hvw, hva, hwa, hsum⟩ := cap_neg_pair ha (hV.norm3 (hS hv₀)) (hV.norm3 (hS hw₀))
    (hcap v₀ hv₀) (hcap w₀ hw₀) hneg
  intro z hz
  by_cases hz1 : z = v₀
  · rw [hz1]; exact hva
  by_cases hz2 : z = w₀
  · rw [hz2]; exact hwa
  -- the negative edges inside the cap form a matching, so `z` is positive to `v₀` and `w₀`
  have h1 : ⟪z, v₀⟫ = 1 := by
    rcases hV.cases (hS hz) (hS hv₀) hz1 with h | h
    · obtain ⟨-, -, -, hs'⟩ := cap_neg_pair ha (hV.norm3 (hS hz)) (hV.norm3 (hS hv₀))
        (hcap z hz) (hcap v₀ hv₀) h
      exact absurd (add_right_cancel (hs'.trans (hsum.symm.trans (add_comm v₀ w₀)))) hz2
    · exact h
  have h2 : ⟪z, w₀⟫ = 1 := by
    rcases hV.cases (hS hz) (hS hw₀) hz2 with h | h
    · obtain ⟨-, -, -, hs'⟩ := cap_neg_pair ha (hV.norm3 (hS hz)) (hV.norm3 (hS hw₀))
        (hcap z hz) (hcap w₀ hw₀) h
      exact absurd (add_right_cancel (hs'.trans hsum.symm)) hz1
    · exact h
  have : ⟪z, v₀ + w₀⟫ = ⟪z, (2 : ℝ) • a⟫ := by rw [hsum]
  rw [inner_add_right, real_inner_smul_right, h1, h2] at this
  linarith

/-- **Lemma 4(2)**, axis structure: if every point of `S ⊆ V` has `⟪z,a⟫ = 1`, then `S` splits
into a transversal `K` and the reflections `2a - k` of some of its points; the residual axes
`k - a` (`k ∈ K`) are pairwise orthogonal, orthogonal to `a`, and have squared norm `2`. -/
theorem cap_axes [DecidableEq E] {V S : Finset E} (hV : IsLocalCode V) (hS : S ⊆ V) {a : E}
    (ha : ⟪a, a⟫ = 1) (hone : ∀ z ∈ S, ⟪z, a⟫ = 1) :
    ∃ K ⊆ S, (∀ k ∈ K, (2 : ℝ) • a - k ∉ K) ∧
      S = K ∪ (K.filter (fun k => (2 : ℝ) • a - k ∈ S)).image (fun k => (2 : ℝ) • a - k) ∧
      S.card = K.card + (K.filter (fun k => (2 : ℝ) • a - k ∈ S)).card ∧
      (∀ k ∈ K, ⟪k - a, k - a⟫ = 2 ∧ ⟪k - a, a⟫ = 0) ∧
      (∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ⟪k - a, k' - a⟫ = 0) := by
  have hf : ∀ v : E, (2 : ℝ) • a - ((2 : ℝ) • a - v) = v := fun v => by abel
  have hfix : ∀ v ∈ S, (2 : ℝ) • a - v ≠ v := by
    intro v hv heq
    have h2 : v = a := by
      have : (2 : ℝ) • v = (2 : ℝ) • a :=
        calc (2 : ℝ) • v = v + v := two_smul ℝ v
          _ = ((2 : ℝ) • a - v) + v := by rw [heq]
          _ = (2 : ℝ) • a := sub_add_cancel _ _
      exact smul_right_injective E (two_ne_zero) this
    have := hV.norm3 (hS hv); rw [h2, ha] at this; norm_num at this
  obtain ⟨K, hKS, hKf, hSK⟩ := exists_transversal S (fun v => (2 : ℝ) • a - v) hf hfix
  refine ⟨K, hKS, hKf, hSK, ?_, ?_, ?_⟩
  · conv_lhs => rw [hSK]
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective]
    · intro x y hxy; simpa using hxy
    · rw [Finset.disjoint_left]
      intro k hk hk'
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 hk'
      have hjK := (Finset.mem_filter.1 hj).1
      apply hKf j hjK
      rw [hjk]; exact hk
  · intro k hk
    have hk1 := hone k (hKS hk)
    have hk3 := hV.norm3 (hS (hKS hk))
    constructor
    · rw [ip_sub_sub, hk3, hk1, real_inner_comm k a, hk1, ha]; norm_num
    · rw [inner_sub_left, hk1, ha]; norm_num
  · intro k hk k' hk' hne
    have hk1 := hone k (hKS hk)
    have hk1' := hone k' (hKS hk')
    have hkk : ⟪k, k'⟫ = 1 := by
      rcases hV.cases (hS (hKS hk)) (hS (hKS hk')) hne with hneg | hpos
      · exfalso
        obtain ⟨-, -, -, hsum⟩ := cap_neg_pair ha (hV.norm3 (hS (hKS hk)))
          (hV.norm3 (hS (hKS hk'))) hk1.ge hk1'.ge hneg
        apply hKf k hk
        have : (2 : ℝ) • a - k = k' := by rw [← hsum]; abel
        rw [this]; exact hk'
      · exact hpos
    rw [ip_sub_sub, hkk, hk1, real_inner_comm k' a, hk1', ha]; norm_num

/-- **Lemma 4(2)**, dimension bound: under the hypotheses of `cap_axes`, `|S| ≤ 2(n-1)` where
`n = finrank E`; more precisely the transversal `K` satisfies `|K| + 1 ≤ n` and `|S| ≤ 2|K|`. -/
theorem cap_transversal_card [DecidableEq E] [FiniteDimensional ℝ E] {K : Finset E} {a : E}
    (ha : ⟪a, a⟫ = 1) (hK1 : ∀ k ∈ K, ⟪k - a, k - a⟫ = 2 ∧ ⟪k - a, a⟫ = 0)
    (hK2 : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ⟪k - a, k' - a⟫ = 0) :
    K.card + 1 ≤ Module.finrank ℝ E := by
  have hinj : Function.Injective (fun k : E => k - a) := sub_left_injective
  have hnot : a ∉ K.image (fun k => k - a) := by
    intro h
    obtain ⟨k, hk, hka⟩ := Finset.mem_image.1 h
    have := (hK1 k hk).2; rw [hka, ha] at this; norm_num at this
  have hcard := card_le_finrank_orth (insert a (K.image (fun k => k - a))) ?_ ?_
  · rwa [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj] at hcard
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · intro h; rw [h, inner_zero_left] at ha; norm_num at ha
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      intro h; have := (hK1 k hk).1; rw [h, inner_zero_left] at this; norm_num at this
  · intro y hy y' hy' hne
    rcases Finset.mem_insert.1 hy with rfl | hy <;> rcases Finset.mem_insert.1 hy' with rfl | hy'
    · exact absurd rfl hne
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy'
      rw [real_inner_comm]; exact (hK1 k hk).2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      exact (hK1 k hk).2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy'
      exact hK2 k hk k' hk' (fun h => hne (by rw [h]))

/-- **Lemma 4(2)**: a cap `S ⊆ V` containing a negative pair has `|S| ≤ 2(n-1)`. -/
theorem cap_card_le_rank [DecidableEq E] [FiniteDimensional ℝ E] {V S : Finset E}
    (hV : IsLocalCode V) (hS : S ⊆ V) {a : E} (ha : ⟪a, a⟫ = 1) (hcap : ∀ v ∈ S, 1 ≤ ⟪v, a⟫)
    {v₀ w₀ : E} (hv₀ : v₀ ∈ S) (hw₀ : w₀ ∈ S) (hne : v₀ ≠ w₀) (hneg : ⟪v₀, w₀⟫ ≤ -1) :
    S.card ≤ 2 * (Module.finrank ℝ E - 1) := by
  have hone := cap_ip_eq_one hV hS ha hcap hv₀ hw₀ hne hneg
  obtain ⟨K, -, -, -, hcard, hK1, hK2⟩ := cap_axes hV hS ha hone
  have := cap_transversal_card ha hK1 hK2
  have hf := Finset.card_filter_le K (fun k => (2 : ℝ) • a - k ∈ S)
  omega

/-- Bessel's inequality along the residual axes `k - a` (`k ∈ K`) of `cap_axes`. -/
theorem bessel_axes [DecidableEq E] {K : Finset E} {a : E}
    (hK1 : ∀ k ∈ K, ⟪k - a, k - a⟫ = 2 ∧ ⟪k - a, a⟫ = 0)
    (hK2 : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ⟪k - a, k' - a⟫ = 0) (x : E) :
    ∑ k ∈ K, ⟪x, k - a⟫ ^ 2 / 2 ≤ ⟪x, x⟫ := by
  have hinj : Function.Injective (fun k : E => k - a) := sub_left_injective
  have hb := bessel_orth (K.image (fun k => k - a)) ?_ ?_ x
  · rw [Finset.sum_image (fun k _ k' _ h => hinj h)] at hb
    calc ∑ k ∈ K, ⟪x, k - a⟫ ^ 2 / 2 = ∑ k ∈ K, ⟪x, k - a⟫ ^ 2 / ⟪k - a, k - a⟫ :=
          Finset.sum_congr rfl fun k hk => by rw [(hK1 k hk).1]
      _ ≤ ⟪x, x⟫ := hb
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    intro h; have := (hK1 k hk).1; rw [h, inner_zero_left] at this; norm_num at this
  · intro y hy y' hy' hne
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy'
    exact hK2 k hk k' hk' (fun h => hne (by rw [h]))

/-- Bessel's inequality along `a`, an extra axis `u₀` (squared norm `8`), and the residual
axes `k - a`. -/
theorem bessel_axes_full [DecidableEq E] {K : Finset E} {a u₀ : E} (ha : ⟪a, a⟫ = 1)
    (hK1 : ∀ k ∈ K, ⟪k - a, k - a⟫ = 2 ∧ ⟪k - a, a⟫ = 0)
    (hK2 : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ⟪k - a, k' - a⟫ = 0)
    (hu₀ : ⟪u₀, u₀⟫ = 8) (hu₀a : ⟪u₀, a⟫ = 0) (hu₀k : ∀ k ∈ K, ⟪u₀, k - a⟫ = 0) (x : E) :
    ⟪x, a⟫ ^ 2 + ⟪x, u₀⟫ ^ 2 / 8 + ∑ k ∈ K, ⟪x, k - a⟫ ^ 2 / 2 ≤ ⟪x, x⟫ := by
  have hinj : Function.Injective (fun k : E => k - a) := sub_left_injective
  have hu₀n : u₀ ∉ K.image (fun k => k - a) := by
    intro h
    obtain ⟨k, hk, hka⟩ := Finset.mem_image.1 h
    have := hu₀k k hk; rw [hka, hu₀] at this; norm_num at this
  have han : a ∉ insert u₀ (K.image (fun k => k - a)) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · rw [h] at hu₀a; rw [hu₀a] at hu₀; norm_num at hu₀
    · obtain ⟨k, hk, hka⟩ := Finset.mem_image.1 h
      have := (hK1 k hk).2; rw [hka, ha] at this; norm_num at this
  have hb := bessel_orth (insert a (insert u₀ (K.image (fun k => k - a)))) ?_ ?_ x
  · rw [Finset.sum_insert han, Finset.sum_insert hu₀n,
      Finset.sum_image (fun k _ k' _ h => hinj h), ha, hu₀, div_one] at hb
    have : ∑ k ∈ K, ⟪x, k - a⟫ ^ 2 / ⟪k - a, k - a⟫ = ∑ k ∈ K, ⟪x, k - a⟫ ^ 2 / 2 :=
      Finset.sum_congr rfl fun k hk => by rw [(hK1 k hk).1]
    linarith
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · intro h; rw [h, inner_zero_left] at ha; norm_num at ha
    rcases Finset.mem_insert.1 hy with rfl | hy
    · intro h; rw [h, inner_zero_left] at hu₀; norm_num at hu₀
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    intro h; have := (hK1 k hk).1; rw [h, inner_zero_left] at this; norm_num at this
  · -- pairwise orthogonality
    have key : ∀ y ∈ insert a (insert u₀ (K.image (fun k => k - a))),
        ∀ y' ∈ insert a (insert u₀ (K.image (fun k => k - a))), y ≠ y' →
          (y = a ∨ y = u₀) → ⟪y, y'⟫ = 0 := by
      intro y hy y' hy' hne hya
      rcases hya with rfl | rfl
      · rcases Finset.mem_insert.1 hy' with rfl | hy'
        · exact absurd rfl hne
        rcases Finset.mem_insert.1 hy' with rfl | hy'
        · rw [real_inner_comm]; exact hu₀a
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy'
        rw [real_inner_comm]; exact (hK1 k hk).2
      · rcases Finset.mem_insert.1 hy' with rfl | hy'
        · exact hu₀a
        rcases Finset.mem_insert.1 hy' with rfl | hy'
        · exact absurd rfl hne
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy'
        exact hu₀k k hk
    intro y hy y' hy' hne
    by_cases hy1 : y = a ∨ y = u₀
    · exact key y hy y' hy' hne hy1
    by_cases hy2 : y' = a ∨ y' = u₀
    · rw [real_inner_comm]; exact key y' hy' y hy (Ne.symm hne) hy2
    push_neg at hy1 hy2
    have hyI : y ∈ K.image (fun k => k - a) := by
      rcases Finset.mem_insert.1 hy with h | h
      · exact absurd h hy1.1
      rcases Finset.mem_insert.1 h with h | h
      · exact absurd h hy1.2
      exact h
    have hyI' : y' ∈ K.image (fun k => k - a) := by
      rcases Finset.mem_insert.1 hy' with h | h
      · exact absurd h hy2.1
      rcases Finset.mem_insert.1 h with h | h
      · exact absurd h hy2.2
      exact h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hyI
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hyI'
    exact hK2 k hk k' hk' (fun h => hne (by rw [h]))

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
