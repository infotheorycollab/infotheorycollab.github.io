import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.DiscreteStability

/-! # Sharp stability of Shearer's inequality for fractional covers

The usual hypothesis of Shearer's inequality is that every index has weight *at least* one.
For monotone submodular functions, in particular for Shannon entropies, the sharp bound of the
total correlation by the deficit holds for such covers with the same constant `K_*`. It needs
only that no two indices of weight exactly one lie in the same sets, and this is necessary. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open Finset InfoTheory

variable {J : Type*} [Fintype J] {r n : ℕ} (A : J → BlockSet r) (c : J → ℝ)

/-- Every index has weight at least one. -/
def IsFractionalCover : Prop := ∀ i, 1 ≤ ∑ j ∈ incident A i, c j

/-- No two indices of weight exactly one belong to the same sets. -/
def CoverSeparates : Prop :=
  ∀ i k, i ≠ k → ∑ j ∈ incident A i, c j = 1 → incident A i ≠ incident A k

/-- For a fractional partition this is the separation hypothesis used before. -/
theorem coverSeparates_iff_injective (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) :
    CoverSeparates A c ↔ Function.Injective (incident A) :=
  ⟨fun h i k hik => by_contra fun hne => h i k hne (hbal i) hik,
    fun h i k hne _ hik => hne (h hik)⟩

private theorem touching_filter (S : BlockSet r) :
    touchingWeight A c S = ∑ j ∈ univ.filter (fun j => (S ∩ A j).Nonempty), c j := by
  unfold touchingWeight hit
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_filter]

private theorem incident_subset {S : BlockSet r} {i : Fin r} (hi : i ∈ S) :
    incident A i ⊆ univ.filter (fun j => (S ∩ A j).Nonempty) := fun j hj =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨i, Finset.mem_inter.mpr ⟨hi, (Finset.mem_filter.mp hj).2⟩⟩⟩

theorem cover_touchingWeight_ge_one (hc : ∀ j, 0 < c j) (hcov : IsFractionalCover A c)
    {S : BlockSet r} (hS : S.Nonempty) : 1 ≤ touchingWeight A c S := by
  obtain ⟨i, hi⟩ := hS
  rw [touching_filter]
  exact (hcov i).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (incident_subset A hi) fun j _ _ => (hc j).le)

theorem cover_touchingWeight_gt_one (hc : ∀ j, 0 < c j) (hcov : IsFractionalCover A c)
    (hsep : CoverSeparates A c) {S : BlockSet r} (hS : 2 ≤ S.card) :
    1 < touchingWeight A c S := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  refine lt_of_le_of_ne
    (cover_touchingWeight_ge_one A c hc hcov (Finset.card_pos.mp (by omega))) fun he => ?_
  rw [touching_filter] at he
  have key : ∀ i ∈ S, incident A i = univ.filter (fun j => (S ∩ A j).Nonempty) := by
    intro i hi
    by_contra hne
    obtain ⟨j, hj, hji⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨incident_subset A hi, hne⟩)
    have hlt := Finset.sum_lt_sum_of_subset (f := c) (incident_subset A hi) hj hji (hc j)
      fun j _ _ => (hc j).le
    have := hcov i
    linarith
  exact hsep a b hab (by rw [key a ha]; exact he.symm) ((key a ha).trans (key b hb).symm)

/-- The hypothesis on the cover says exactly that every denominator in `K_*` is positive. -/
theorem coverSeparates_iff (hc : ∀ j, 0 < c j) (hcov : IsFractionalCover A c) :
    CoverSeparates A c ↔ ∀ S : BlockSet r, 2 ≤ S.card → 1 < touchingWeight A c S := by
  refine ⟨fun h S hS => cover_touchingWeight_gt_one A c hc hcov h hS, fun h i k hne h1 hik => ?_⟩
  have h2 := h {i, k} (Finset.card_pair hne).ge
  have h3 : univ.filter (fun j => (({i, k} : BlockSet r) ∩ A j).Nonempty) = incident A i := by
    refine Finset.Subset.antisymm (fun j hj => ?_) (incident_subset A (by simp))
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp hx1 with rfl | hx1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩
    · rw [Finset.mem_singleton] at hx1
      subst hx1
      rw [hik]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩
  rw [touching_filter, h3, h1] at h2
  exact lt_irrefl _ h2

theorem cover_constant_pos (hr : 2 ≤ r) (hc : ∀ j, 0 < c j) (hcov : IsFractionalCover A c)
    (hsep : CoverSeparates A c) : 0 < commutingConstant A c hr := by
  obtain ⟨S, hS, he⟩ := commutingConstant_attained A c hr
  rw [← he]
  have hcS : (1 : ℝ) < S.card := by exact_mod_cast (show 1 < S.card from hS)
  exact div_pos (sub_pos.mpr hcS)
    (sub_pos.mpr (cover_touchingWeight_gt_one A c hc hcov hsep hS))

private theorem card_hits (S : BlockSet r) : (S.card : ℝ) = ∑ i, hit S {i} := by
  simp [hit_singleton]

private theorem deficit_eval (g : CoverageOn (univ : BlockSet r)) :
    blockDeficit A c g.eval =
      ∑ S : BlockSet r, g.weight S * (touchingWeight A c S - hit S univ) := by
  unfold blockDeficit CoverageOn.eval touchingWeight
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have he : (∑ j, c j * ∑ S : BlockSet r, g.weight S * hit S (A j)) =
      ∑ S : BlockSet r, g.weight S * ∑ j, c j * hit S (A j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [he]

private theorem correlation_eval (g : CoverageOn (univ : BlockSet r)) :
    blockTotalCorrelation g.eval =
      ∑ S : BlockSet r, g.weight S * ((S.card : ℝ) - hit S univ) := by
  unfold blockTotalCorrelation CoverageOn.eval
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [card_hits, Finset.mul_sum]

/-- **The combinatorial bound for covers.** It holds for every polymatroid. -/
theorem cover_bound (hr : 2 ≤ r) (hc : ∀ j, 0 < c j) (hcov : IsFractionalCover A c)
    (hsep : CoverSeparates A c) (h : BlockSet r → ℝ) (hh : IsPolymatroid r h) :
    blockTotalCorrelation h ≤ commutingConstant A c hr * blockDeficit A c h := by
  have hK := cover_constant_pos A c hr hc hcov hsep
  obtain ⟨g, hg, hgS, hgT⟩ := exists_normal_polymatroid_minorant univ h hh
  have htc : blockTotalCorrelation g.eval = blockTotalCorrelation h := by
    unfold blockTotalCorrelation
    simp_rw [hgS _ (Finset.mem_univ _), hgT]
  have hδ : blockDeficit A c g.eval ≤ blockDeficit A c h := by
    unfold blockDeficit
    rw [hgT]
    exact sub_le_sub_right (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hg _ (Finset.subset_univ _)) (hc j).le)) _
  have hatom (S : BlockSet r) : (S.card : ℝ) - hit S univ ≤
      commutingConstant A c hr * (touchingWeight A c S - hit S univ) := by
    by_cases hS : 2 ≤ S.card
    · have hNe : S.Nonempty := Finset.card_pos.mp (by omega)
      rw [hit_univ hNe]
      exact (div_le_iff₀ (sub_pos.mpr (cover_touchingWeight_gt_one A c hc hcov hsep hS))).mp
        (le_commutingConstant A c hr hS)
    · by_cases h0 : S = ∅
      · simp [h0, hit, touchingWeight]
      · have hNe := Finset.nonempty_iff_ne_empty.mpr h0
        have hp : 0 < S.card := Finset.card_pos.mpr hNe
        have h1 : (S.card : ℝ) = 1 := by exact_mod_cast (by omega : S.card = 1)
        rw [hit_univ hNe, h1, sub_self]
        exact mul_nonneg hK.le
          (sub_nonneg.mpr (cover_touchingWeight_ge_one A c hc hcov hNe))
  rw [← htc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hδ hK.le)
  rw [correlation_eval, deficit_eval, Finset.mul_sum]
  refine Finset.sum_le_sum (fun S _ => ?_)
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hatom S) (g.nonneg S)

/-- A maximizing coverage atom attains the bound for every positive multiple. -/
theorem cover_step_sharp (hr : 2 ≤ r) (hc : ∀ j, 0 < c j)
    (hcov : IsFractionalCover A c) (hsep : CoverSeparates A c) {S : BlockSet r}
    (hS : 2 ≤ S.card) (he : coverageRatio A c S = commutingConstant A c hr) {t : ℝ} (ht : 0 < t) :
    0 < blockDeficit A c (fun T => t * hit S T) ∧
      blockTotalCorrelation (fun T => t * hit S T) =
        commutingConstant A c hr * blockDeficit A c (fun T => t * hit S T) := by
  have hNe : S.Nonempty := Finset.card_pos.mp (by omega)
  have hden : 0 < touchingWeight A c S - 1 :=
    sub_pos.mpr (cover_touchingWeight_gt_one A c hc hcov hsep hS)
  have hδ : blockDeficit A c (fun T => t * hit S T) = t * (touchingWeight A c S - 1) := by
    unfold blockDeficit touchingWeight
    dsimp only
    rw [hit_univ hNe, mul_one, mul_sub, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have htc : blockTotalCorrelation (fun T => t * hit S T) = t * ((S.card : ℝ) - 1) := by
    unfold blockTotalCorrelation
    dsimp only
    rw [hit_univ hNe, mul_one, mul_sub, mul_one, card_hits, Finset.mul_sum]
  have hratio : (S.card : ℝ) - 1 = commutingConstant A c hr * (touchingWeight A c S - 1) :=
    (div_eq_iff hden.ne').mp he
  rw [hδ, htc, hratio]
  exact ⟨mul_pos ht hden, by ring⟩

/-- **Sharp Shearer stability for fractional covers, the bound.** -/
theorem shearer_cover_stability (hr : 2 ≤ r) (hc : ∀ j, 0 < c j)
    (hcov : IsFractionalCover A c) (hsep : CoverSeparates A c)
    (P : ProbDist (Fin r → Fin n)) :
    (∑ i : Fin r, subsetEntropyVec P {i}) - subsetEntropyVec P univ ≤
      commutingConstant A c hr *
        ((∑ j, c j * subsetEntropyVec P (A j)) - subsetEntropyVec P univ) :=
  cover_bound A c hr hc hcov hsep _ (Bridge.subsetEntropyVec_isPolymatroid P)

private theorem deficit_repeated {S : BlockSet r} (hS : S.Nonempty)
    (Q : ProbDist (Fin n)) (b₀ : Fin n) :
    (∑ j, c j * subsetEntropyVec (repeated S Q b₀) (A j)) -
      subsetEntropyVec (repeated S Q b₀) univ =
        shannonEntropy Q * (touchingWeight A c S - 1) := by
  simp only [subsetEntropyVec_repeated]
  rw [hit_univ hS, mul_sub, touchingWeight, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem correlation_repeated {S : BlockSet r} (hS : S.Nonempty)
    (Q : ProbDist (Fin n)) (b₀ : Fin n) :
    (∑ i : Fin r, subsetEntropyVec (repeated S Q b₀) {i}) -
      subsetEntropyVec (repeated S Q b₀) univ = shannonEntropy Q * ((S.card : ℝ) - 1) := by
  simp only [subsetEntropyVec_repeated]
  rw [hit_univ hS, mul_sub, card_hits, Finset.mul_sum]

/-- **Sharp Shearer stability for fractional covers, attainment.** -/
theorem shearer_cover_sharp (hr : 2 ≤ r) (hc : ∀ j, 0 < c j)
    (hcov : IsFractionalCover A c) (hsep : CoverSeparates A c) :
    ∃ S : BlockSet r, 2 ≤ S.card ∧ ∀ (n : ℕ) (Q : ProbDist (Fin n)) (b₀ : Fin n),
      0 < shannonEntropy Q →
      let h := subsetEntropyVec (repeated S Q b₀)
      0 < (∑ j, c j * h (A j)) - h univ ∧
        (∑ i : Fin r, h {i}) - h univ =
          commutingConstant A c hr * ((∑ j, c j * h (A j)) - h univ) := by
  obtain ⟨S, hS, he⟩ := commutingConstant_attained A c hr
  have hNe : S.Nonempty := Finset.card_pos.mp (by omega)
  have hden : 0 < touchingWeight A c S - 1 :=
    sub_pos.mpr (cover_touchingWeight_gt_one A c hc hcov hsep hS)
  refine ⟨S, hS, fun n Q b₀ hQ => ?_⟩
  have hratio : (S.card : ℝ) - 1 = commutingConstant A c hr * (touchingWeight A c S - 1) :=
    (div_eq_iff hden.ne').mp he
  dsimp only
  rw [deficit_repeated A c hNe, correlation_repeated hNe, hratio]
  exact ⟨mul_pos hQ hden, by ring⟩

/-- **The separation hypothesis is necessary.** If two indices of weight one lie in the same
sets, repeating a variable on them gives deficit zero and total correlation `H(B)`. -/
theorem shearer_cover_necessary (hsep : ¬ CoverSeparates A c) :
    ∃ S : BlockSet r, S.card = 2 ∧ ∀ (n : ℕ) (Q : ProbDist (Fin n)) (b₀ : Fin n),
      let h := subsetEntropyVec (repeated S Q b₀)
      (∑ j, c j * h (A j)) - h univ = 0 ∧ (∑ i : Fin r, h {i}) - h univ = shannonEntropy Q := by
  unfold CoverSeparates at hsep
  push_neg at hsep
  obtain ⟨i, k, hne, h1, hik⟩ := hsep
  have hcard : ({i, k} : BlockSet r).card = 2 := Finset.card_pair hne
  have hNe : ({i, k} : BlockSet r).Nonempty := ⟨i, by simp⟩
  have hw : touchingWeight A c {i, k} = 1 := by
    have h3 : univ.filter (fun j => (({i, k} : BlockSet r) ∩ A j).Nonempty) = incident A i := by
      refine Finset.Subset.antisymm (fun j hj => ?_) (incident_subset A (by simp))
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_insert.mp hx1 with rfl | hx1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩
      · rw [Finset.mem_singleton] at hx1
        subst hx1
        rw [hik]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩
    rw [touching_filter, h3, h1]
  refine ⟨{i, k}, hcard, fun n Q b₀ => ?_⟩
  dsimp only
  rw [deficit_repeated A c hNe, correlation_repeated hNe, hw, hcard]
  exact ⟨by ring, by push_cast; ring⟩

run_cmd do
  for result in #[``coverSeparates_iff_injective, ``coverSeparates_iff, ``cover_constant_pos,
      ``cover_bound, ``cover_step_sharp, ``shearer_cover_stability, ``shearer_cover_sharp,
      ``shearer_cover_necessary] do
    for ax in (← Lean.collectAxioms result) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "nonstandard axiom {ax} used by {result}"

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
