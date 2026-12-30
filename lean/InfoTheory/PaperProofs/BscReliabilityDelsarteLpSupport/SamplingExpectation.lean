import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SampledPairSum

/-!
# Exact expectation for Bernoulli subcodes

The expectation of a term retained by the sampled subcode depends on the
number of message indices it requires. Applied to the rank-counting bounds,
this turns pair and triple likelihood sums into a quadratic lower bound.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private theorem bernoulli_sum_filter {α : Type*} {M : ℕ} (ρ : ℝ) (S : Finset α)
    (required : α → Finset (Fin M)) (f : α → ℝ) :
    (∑ J ∈ (Finset.univ : Finset (Fin M)).powerset,
      bernWeight M ρ J * ∑ a ∈ S.filter (fun a => required a ⊆ J), f a) =
      ∑ a ∈ S, ρ ^ (required a).card * f a := by
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun J => required a ⊆ J),
          bernWeight M ρ J * f a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs <;> simp
    _ = _ := by rw [← Finset.sum_mul, sum_bernWeight_superset]

private theorem Dval_le_sum_erase {M : ℕ} (J : Finset (Fin M)) {v : Fin M → ℝ}
    (hv : ∀ i, 0 ≤ v i) (m : Fin M) :
    Dval J v ≤ ∑ i ∈ J.erase m, v i := by
  by_cases hJ : J.Nonempty
  · unfold Dval
    rw [dite_eq_left hJ]
    by_cases hm : m ∈ J
    · have hsup : v m ≤ (J.image v).sup' (Finset.image_nonempty.mpr hJ) id :=
        Finset.le_sup' id (Finset.mem_image_of_mem v hm)
      linarith [Finset.add_sum_erase J v hm]
    · obtain ⟨i, hi⟩ := hJ
      have hsup : v i ≤ (J.image v).sup' (Finset.image_nonempty.mpr ⟨i, hi⟩) id :=
        Finset.le_sup' id (Finset.mem_image_of_mem v hi)
      rw [Finset.erase_eq_of_notMem hm]
      exact sub_le_self _ ((hv i).trans hsup)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    simp [Dval]

private theorem Dval_eq_sum_erase_max {M : ℕ} {J : Finset (Fin M)} {v : Fin M → ℝ}
    {m : Fin M} (hm : m ∈ J) (hmax : ∀ i ∈ J, v i ≤ v m) :
    Dval J v = ∑ i ∈ J.erase m, v i := by
  have hJ : J.Nonempty := ⟨m, hm⟩
  have hsup : (J.image v).sup' (Finset.image_nonempty.mpr hJ) id = v m := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hmax i hi
    · exact Finset.le_sup' id (Finset.mem_image_of_mem v hm)
  rw [Dval, dite_eq_left hJ, hsup]
  linarith [Finset.add_sum_erase J v hm]

/-- Restricting to a Bernoulli subcode scales the full-code excess likelihood
by at most the inclusion probability. -/
theorem bernoulli_Dval_le {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (∑ J ∈ (Finset.univ : Finset (Fin M)).powerset, bernWeight M ρ J * Dval J v) ≤
      ρ * Dval Finset.univ v := by
  have hU : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image Finset.univ v hU
  have hfilter (J : Finset (Fin M)) :
      (Finset.univ.erase m).filter (fun i => ({i} : Finset (Fin M)) ⊆ J) = J.erase m := by
    ext i
    simp [Finset.singleton_subset_iff, and_comm]
  calc
    _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset,
        bernWeight M ρ J * ∑ i ∈ J.erase m, v i :=
      Finset.sum_le_sum fun J _ =>
        mul_le_mul_of_nonneg_left (Dval_le_sum_erase J hv m) (bernWeight_nonneg hρ0 hρ1 J)
    _ = ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset,
        bernWeight M ρ J * ∑ i ∈ (Finset.univ.erase m).filter (fun i => ({i} : Finset (Fin M)) ⊆ J),
          v i := by
      exact Finset.sum_congr rfl fun J _ => by rw [hfilter J]
    _ = ρ * ∑ i ∈ Finset.univ.erase m, v i := by
      rw [bernoulli_sum_filter]
      simp only [Finset.card_singleton, pow_one, Finset.mul_sum]
    _ = _ := by rw [Dval_eq_sum_erase_max hm hmax]

private theorem bernoulli_T2val {M : ℕ} (ρ : ℝ) (v : Fin M → ℝ) :
    (∑ J ∈ (Finset.univ : Finset (Fin M)).powerset, bernWeight M ρ J * T2val J v) =
      ρ ^ 2 * T2val Finset.univ v := by
  let pairs := ((Finset.univ : Finset (Fin M)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  let needed (p : Fin M × Fin M) : Finset (Fin M) := {p.1, p.2}
  let value (p : Fin M × Fin M) := min (v p.1) (v p.2)
  have hfilter (J : Finset (Fin M)) :
      T2val J v = ∑ p ∈ pairs.filter (fun p => needed p ⊆ J), value p := by
    unfold T2val value
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp [pairs, needed, Finset.insert_subset_iff, Finset.singleton_subset_iff, and_comm]
  calc
    _ = ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset,
        bernWeight M ρ J * ∑ p ∈ pairs.filter (fun p => needed p ⊆ J), value p := by
      simp_rw [hfilter]
    _ = ∑ p ∈ pairs, ρ ^ (needed p).card * value p := bernoulli_sum_filter ρ pairs needed value
    _ = _ := by
      rw [T2val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [show (needed p).card = 2 from Finset.card_pair_eq_two_iff.mpr hlt.ne]

private theorem bernoulli_T3val {M : ℕ} (ρ : ℝ) (v : Fin M → ℝ) :
    (∑ J ∈ (Finset.univ : Finset (Fin M)).powerset, bernWeight M ρ J * T3val J v) =
      ρ ^ 3 * T3val Finset.univ v := by
  let triples := (((Finset.univ : Finset (Fin M)) ×ˢ Finset.univ) ×ˢ Finset.univ).filter
    (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2)
  let needed (t : (Fin M × Fin M) × Fin M) : Finset (Fin M) := {t.1.1, t.1.2, t.2}
  let value (t : (Fin M × Fin M) × Fin M) := min (v t.1.1) (min (v t.1.2) (v t.2))
  have hfilter (J : Finset (Fin M)) :
      T3val J v = ∑ t ∈ triples.filter (fun t => needed t ⊆ J), value t := by
    unfold T3val value
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t
    simp [triples, needed, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      and_left_comm, and_assoc, and_comm]
  calc
    _ = ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset,
        bernWeight M ρ J * ∑ t ∈ triples.filter (fun t => needed t ⊆ J), value t := by
      simp_rw [hfilter]
    _ = ∑ t ∈ triples, ρ ^ (needed t).card * value t := bernoulli_sum_filter ρ triples needed value
    _ = _ := by
      rw [T3val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp ht).2
      have hnot : t.1.1 ∉ ({t.1.2, t.2} : Finset (Fin M)) := by
        simp [h₁.ne, (h₁.trans h₂).ne]
      have hcard : (needed t).card = 3 := by
        unfold needed
        rw [Finset.card_insert_of_notMem hnot, Finset.card_pair_eq_two_iff.mpr h₂.ne]
      rw [hcard]

/-- The sampled excess likelihood is bounded below by the pair and triple
contributions, with inclusion probabilities `ρ²` and `ρ³`. -/
theorem bernoulli_rank_counting {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ρ ^ 2 * T2val Finset.univ v - ρ ^ 3 * T3val Finset.univ v ≤ ρ * Dval Finset.univ v := by
  calc
    _ = ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset,
        bernWeight M ρ J * (T2val J v - T3val J v) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, bernoulli_T2val, bernoulli_T3val]
    _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset, bernWeight M ρ J * Dval J v :=
      Finset.sum_le_sum fun J _ =>
        mul_le_mul_of_nonneg_left (bonferroni_rank_counting J hv).1 (bernWeight_nonneg hρ0 hρ1 J)
    _ ≤ _ := bernoulli_Dval_le hM hρ0 hρ1 hv

private theorem prodTrans_nonneg {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n : ℕ}
    (x : Fin n → Bool) (y : Fin n → Y) : 0 ≤ W.prodTrans x y := by
  apply Finset.prod_nonneg
  intro t _
  unfold BinaryDMC.trans
  split_ifs
  · exact W.P1_nonneg _
  · exact W.P0_nonneg _

/-- Averaging the rank-counting bound over channel outputs gives the sampled
pair and triple overlap inequality for the actual ML error of the code. -/
theorem bernoulli_likelihood_overlap {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (hM : 0 < M) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ ^ 2 * (∑ y : Fin n → Y, T2val Finset.univ (fun i => W.prodTrans (C i) y)) -
        ρ ^ 3 * (∑ y : Fin n → Y, T3val Finset.univ (fun i => W.prodTrans (C i) y)) ≤
      ρ * (M : ℝ) * Pe W C := by
  let v (y : Fin n → Y) (i : Fin M) := W.prodTrans (C i) y
  have hv (y : Fin n → Y) (i : Fin M) : 0 ≤ v y i := prodTrans_nonneg W (C i) y
  have hU : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hPe : (M : ℝ) * Pe W C = ∑ y : Fin n → Y, Dval Finset.univ (v y) := by
    rw [Pe, dite_eq_right hM.ne', ← mul_assoc, one_div, mul_inv_cancel₀ hM', one_mul]
    simp only [Dval, dite_eq_left hU, v]
  calc
    _ = ∑ y : Fin n → Y, (ρ ^ 2 * T2val Finset.univ (v y) - ρ ^ 3 * T3val Finset.univ (v y)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ y : Fin n → Y, ρ * Dval Finset.univ (v y) :=
      Finset.sum_le_sum fun y _ => bernoulli_rank_counting hM hρ0 hρ1 (hv y)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc, hPe]

/-- Assemble the finite converse from the pair-overlap lower bound and the
triple-overlap upper bound. Both hypotheses concern the given code and channel. -/
theorem sampled_pair_sum_of_overlap_bounds {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (hM : 0 < M) (hz : 0 ≤ W.zCoeff)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hκ0 : 0 ≤ W.kappaW) (hκ1 : W.kappaW ≤ 1)
    (hPair : c * Sz W.zCoeff C ≤
      (∑ y : Fin n → Y, T2val Finset.univ (fun i => W.prodTrans (C i) y)) / (M : ℝ))
    (hTriple :
      (∑ y : Fin n → Y, T3val Finset.univ (fun i => W.prodTrans (C i) y)) / (M : ℝ) ≤
        (1 / 2 : ℝ) * (M : ℝ) ^ W.kappaW * (Sz W.zCoeff C) ^ (2 - W.kappaW)) :
    (c ^ 2 / 2) * min (Sz W.zCoeff C) ((Sz W.zCoeff C / (M : ℝ)) ^ W.kappaW) ≤ Pe W C := by
  let pairTotal := ∑ y : Fin n → Y, T2val Finset.univ (fun i => W.prodTrans (C i) y)
  let tripleTotal := ∑ y : Fin n → Y, T3val Finset.univ (fun i => W.prodTrans (C i) y)
  change c * Sz W.zCoeff C ≤ pairTotal / (M : ℝ) at hPair
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hS : 0 ≤ Sz W.zCoeff C := by
    unfold Sz
    positivity
  have hT : 0 ≤ tripleTotal / (M : ℝ) := by
    apply div_nonneg _ hM'.le
    apply Finset.sum_nonneg
    intro y _
    exact T3val_nonneg _ (fun i => prodTrans_nonneg W (C i) y)
  refine bernoulli_sampling_optimize hc0 hc1 hS hT hM' hκ0 hκ1 hTriple ?_
  intro ρ hρ hρ1
  have hd : 0 < ρ * (M : ℝ) := mul_pos hρ hM'
  have hquad : (ρ ^ 2 * pairTotal - ρ ^ 3 * tripleTotal) / (ρ * (M : ℝ)) ≤ Pe W C := by
    apply (div_le_iff₀ hd).mpr
    rw [mul_comm (Pe W C) (ρ * (M : ℝ))]
    exact bernoulli_likelihood_overlap W C hM hρ.le hρ1
  have hp : ρ * (c * Sz W.zCoeff C) ≤ ρ ^ 2 * pairTotal / (ρ * (M : ℝ)) := by
    apply (le_div_iff₀ hd).mpr
    calc
      _ = ρ ^ 2 * (c * Sz W.zCoeff C * (M : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hM').mp hPair) (sq_nonneg _)
  have ht : ρ ^ 3 * tripleTotal / (ρ * (M : ℝ)) = ρ ^ 2 * (tripleTotal / (M : ℝ)) := by
    field_simp [hρ.ne', hM'.ne']
  rw [sub_div, ht] at hquad
  exact (sub_le_sub_right hp _).trans hquad

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
