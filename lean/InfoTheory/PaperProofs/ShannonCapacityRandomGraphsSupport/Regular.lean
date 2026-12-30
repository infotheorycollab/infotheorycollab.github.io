import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.CliquePart

/-!
# Every `O(log n)`-set splits into `(2+ε) log₂ n` cliques of bounded size
-/

open scoped BigOperators
open Filter

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

section core
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Counting ordered pairs across a symmetric family of pairs of parts. -/
lemma two_mul_rect_count (P : Finpartition (Finset.univ : Finset α))
    (Lo : Finset (Finset α × Finset α)) (hLo : Lo ⊆ P.parts.offDiag)
    (hsymm : ∀ i ∈ Lo, i.swap ∈ Lo) (R : Sym2 α → Prop) [DecidablePred R] :
    2 * ((Lo.biUnion fun i => rect i.1 i.2).filter R).card =
      ∑ i ∈ Lo, ((i.1 ×ˢ i.2).filter fun a => R s(a.1, a.2)).card := by
  classical
  set F := Lo.biUnion fun i => rect i.1 i.2 with hF
  have hFs : F ⊆ pairsIn (Finset.univ : Finset α) :=
    Finset.biUnion_subset.2 fun i _ => rect_subset (Finset.subset_univ _) (Finset.subset_univ _)
  have h1 := card_offDiag_filter (Finset.univ : Finset α) fun e => e ∈ F ∧ R e
  have h2 : (pairsIn (Finset.univ : Finset α)).filter (fun e => e ∈ F ∧ R e) = F.filter R := by
    ext e; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hFs h.1, h⟩⟩
  rw [h2] at h1
  rw [← h1, ← Finset.card_biUnion]
  · congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, hF,
      Finset.mem_biUnion, mem_rect, Finset.mem_product]
    constructor
    · rintro ⟨-, ⟨i, hi, -, h | h⟩, hR⟩
      · exact ⟨i, hi, h, hR⟩
      · exact ⟨i.swap, hsymm i hi, ⟨h.2, h.1⟩, hR⟩
    · rintro ⟨i, hi, h, hR⟩
      have hne : x ≠ y := by
        rintro rfl
        obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 (hLo hi)
        exact hab (P.eq_of_mem_parts ha hb h.1 h.2)
      exact ⟨hne, ⟨i, hi, hne, Or.inl h⟩, hR⟩
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y⟩ hx hy
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hx).1
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hy).1
    obtain ⟨ha, hb, -⟩ := Finset.mem_offDiag.1 (hLo hi)
    obtain ⟨ha', hb', -⟩ := Finset.mem_offDiag.1 (hLo hj)
    exact hij (Prod.ext (P.eq_of_mem_parts ha ha' hx1 hy1) (P.eq_of_mem_parts hb hb' hx2 hy2))

/-- The numerical estimate behind the degree bound. -/
lemma degree_numerics {u s t L M ε η lam E Lo r : ℝ} (hu : 1 ≤ u) (hs : 0 < s) (hL : 0 < L)
    (ht : 0 ≤ t) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 ≤ η) (hE : E ≤ t ^ 2 * η + Lo)
    (hlam : 2 * lam ≤ 2 + ε / 8) (hlam0 : 0 ≤ lam)
    (hLo : Lo * s ^ 2 ≤ 2 * lam * (u * (s + 1) * L + L * r)) (hr0 : 0 ≤ r) (hus : L ≤ u * s)
    (hts : t * s ≤ M * L) (hηM : η * M ^ 2 ≤ ε / 8) (h1s : 40 ≤ ε * s) (hrL : 40 * r ≤ ε * L) :
    E * s ≤ u * ((2 + 3 * ε / 8) * L) := by
  have h1 : t ^ 2 * η * s ≤ u * (ε / 8 * L) := by
    have h2 : (t * s) ^ 2 ≤ (M * L) ^ 2 := pow_le_pow_left₀ (by positivity) hts 2
    have h3 : t ^ 2 * η * s * s ≤ u * (ε / 8 * L) * s := by
      calc _ = η * (t * s) ^ 2 := by ring
        _ ≤ η * (M * L) ^ 2 := by gcongr
        _ = η * M ^ 2 * L * L := by ring
        _ ≤ ε / 8 * L * (u * s) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 hs
  have h4 : Lo * s ≤ u * ((2 + ε / 4) * L) := by
    have h5 : L * r ≤ u * s * r := mul_le_mul_of_nonneg_right hus hr0
    have h6 : s + 1 ≤ s * (1 + ε / 40) := by nlinarith
    have h7 : 2 * lam * (u * (s + 1) * L + L * r) ≤
        (2 + ε / 8) * (u * s * L * (1 + ε / 20)) := by
      have h8 : u * (s + 1) * L + L * r ≤ u * s * L * (1 + ε / 20) := by
        have h9 : u * (s + 1) * L ≤ u * (s * (1 + ε / 40)) * L := by gcongr
        have h10 : u * s * r ≤ u * s * (ε / 40 * L) := by gcongr; linarith
        nlinarith
      have h11 : 0 ≤ u * (s + 1) * L + L * r := by positivity
      exact mul_le_mul hlam h8 h11 (by positivity)
    have h12 : (2 + ε / 8) * (1 + ε / 20) ≤ 2 + ε / 4 := by nlinarith
    have h13 : Lo * s * s ≤ u * ((2 + ε / 4) * L) * s := by
      calc _ = Lo * s ^ 2 := by ring
        _ ≤ _ := hLo
        _ ≤ _ := h7
        _ = u * s * L * ((2 + ε / 8) * (1 + ε / 20)) := by ring
        _ ≤ u * s * L * (2 + ε / 4) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h13 hs
  have h14 := mul_le_mul_of_nonneg_right hE hs.le
  nlinarith

lemma lam_aux {ε h : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hh : h ≤ ε / 32) :
    2 ≤ (2 + ε / 8) * (1 - h) := by
  have h1 : (2 + ε / 8) * h ≤ (2 + ε / 8) * (ε / 32) :=
    mul_le_mul_of_nonneg_left hh (by linarith)
  nlinarith

set_option maxHeartbeats 1600000 in
/-- Deterministic form of the clique-partition proposition for a graph on `α`. -/
theorem cp_core [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {L M ε d η τ : ℝ} {t0 b : ℕ} (hL : 1 ≤ L) (hM : 0 < M) (hε : 0 < ε) (hε1 : ε < 1)
    (hd0 : 0 < d) (hh : h2 d ≤ ε / 32) (hd1 : d ≤ 1) (hη : 0 < η) (hηd : η ≤ d / 2)
    (hηM : η * M ^ 2 ≤ ε / 8) (hb : 1 ≤ b) (hbM : M / b ≤ ε / 16) (ht0 : 1 ≤ t0)
    (ht0M : M / t0 ≤ ε / 16) (hτ : 0 < τ) (hτM : τ * M ≤ ε / 16)
    (hητ : 4 * b * η ≤ τ * (d / 2) ^ b)
    (hcard : (Fintype.card α : ℝ) ≤ M * L) (ht0c : t0 ≤ Fintype.card α)
    (hbig : (SzemerediRegularity.bound η t0 : ℝ) * (40 / ε + 1) ≤ Fintype.card α)
    (hbig2 : 16 * (SzemerediRegularity.bound η t0 : ℝ) ≤ ε * L)
    (hrL : 40 * L ^ (1 / 2 : ℝ) ≤ ε * L)
    (HR : ∀ (S' : Finset α) (I : Finset (Finset α × Finset α)),
      I.card ≤ SzemerediRegularity.bound η t0 ^ 2 → (∀ i ∈ I, i.1 ⊆ S' ∧ i.2 ⊆ S') →
      (eIn G (I.biUnion fun i => rect i.1 i.2) : ℝ) ≤ d * (I.biUnion fun i => rect i.1 i.2).card →
      (1 - h2 d) * ((I.biUnion fun i => rect i.1 i.2).card : ℝ) ≤
        S'.card * L + L ^ (3 / 2 : ℝ)) :
    ∃ Q : ℕ, (Q : ℝ) ≤ (2 + ε) * L ∧ CliquePartition G Finset.univ Q b := by
  classical
  obtain ⟨P, hPeq, hPl, hPu, hPreg⟩ := szemeredi_regularity (G := G) hη ht0c
  set Tr := SzemerediRegularity.bound η t0 with hTr
  set t := P.parts.card with ht
  set v := Fintype.card α with hv
  set s := v / t with hs
  have ht1 : 1 ≤ t := ht0.trans hPl
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htT : (t : ℝ) ≤ Tr := by exact_mod_cast hPu
  have hL0 : 0 < L := by linarith
  have hts : (t : ℝ) * s ≤ v := by exact_mod_cast Nat.mul_div_le v t
  have hsize : ∀ p ∈ P.parts, s ≤ p.card ∧ p.card ≤ s + 1 := fun p hp => by
    have h1 := hPeq.average_le_card_part hp
    have h2 := hPeq.card_part_le_average_add_one hp
    rw [Finset.card_univ] at h1 h2
    exact ⟨h1, h2⟩
  have hs40 : 40 ≤ ε * s := by
    have h1 : (v : ℝ) < t * (s + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ v (by omega : 0 < t)
    have h2 : (40 / ε + 1) < s + 1 := by
      have h3 : (t : ℝ) * (40 / ε + 1) ≤ Tr * (40 / ε + 1) := by gcongr
      have h4 : (t : ℝ) * (40 / ε + 1) < t * (s + 1) := by linarith
      exact lt_of_mul_lt_mul_left h4 (by linarith)
    have h3 : 40 / ε ≤ s := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at h3
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hs0 : (0 : ℝ) < s := by linarith
  have hdisj : ∀ p ∈ P.parts, ∀ q ∈ P.parts, p ≠ q → Disjoint p q := fun p hp q hq hpq =>
    P.disjoint hp hq hpq
  let H : Finset α → Finset α → Prop := fun p q =>
    p ≠ q ∧ (¬ G.IsUniform η p q ∨ (G.edgeDensity p q : ℝ) < d)
  have hHs : ∀ p q, H p q → H q p := by
    rintro p q ⟨h1, h2⟩
    refine ⟨h1.symm, h2.imp (fun h h' => h h'.symm) fun h => ?_⟩
    rwa [SimpleGraph.edgeDensity_comm]
  set Dg := ⌊(2 + 3 * ε / 8) * L / s⌋₊ with hDg
  have hΔ0 : 0 ≤ (2 + 3 * ε / 8) * L / s := by positivity
  -- degree bound
  have hdeg : ∀ U ⊆ P.parts, U.Nonempty → ∃ u ∈ U, (U.filter fun w => H u w).card ≤ Dg := by
    intro U hU hUn
    by_contra! hcon
    have hu1 : (1 : ℝ) ≤ U.card := by exact_mod_cast hUn.card_pos
    rcases lt_or_ge ((U.card : ℝ) * s) L with hsm | hlg
    · obtain ⟨u, hu⟩ := hUn
      have h1 := hcon u hu
      have h2 : (U.filter fun w => H u w).card ≤ U.card := Finset.card_filter_le _ _
      have h3 : U.card ≤ Dg := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hs0]; nlinarith
      omega
    · let Ed := U.offDiag.filter fun i => H i.1 i.2
      let Lo := U.offDiag.filter fun i => (G.edgeDensity i.1 i.2 : ℝ) < d
      have hEd : (U.card : ℝ) * ((2 + 3 * ε / 8) * L) < Ed.card * s := by
        have h1 : Ed.card = ∑ u ∈ U, (U.filter fun w => H u w).card := by
          have h2 : Ed = (U ×ˢ U).filter fun i => H i.1 i.2 := by
            ext i
            simp only [Ed, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
            exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2, h.2.1⟩, h.2⟩⟩
          rw [h2, Finset.card_filter, Finset.sum_product]
          exact Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
        have h2 : ∀ u ∈ U, (2 + 3 * ε / 8) * L / s < ((U.filter fun w => H u w).card : ℝ) :=
          fun u hu => (Nat.floor_lt hΔ0).1 (hcon u hu)
        have h3 := Finset.sum_lt_sum_of_nonempty hUn h2
        rw [Finset.sum_const, nsmul_eq_mul] at h3
        have h4 : ((∑ u ∈ U, (U.filter fun w => H u w).card : ℕ) : ℝ) =
          ∑ u ∈ U, ((U.filter fun w => H u w).card : ℝ) := by push_cast; rfl
        rw [← h4, ← h1, mul_div_assoc', div_lt_iff₀ hs0] at h3
        exact h3
      have hEdle : (Ed.card : ℝ) ≤ (t : ℝ) ^ 2 * η + Lo.card := by
        have h1 : Ed ⊆ P.nonUniforms G η ∪ Lo := by
          rintro ⟨p, q⟩ hi
          obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hi
          obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.1 h1
          rcases h3 with h3 | h3
          · exact Finset.mem_union_left _
              ((P.mk_mem_nonUniforms G).2 ⟨hU hp, hU hq, hpq, h3⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h3⟩)
        have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        have h3 : ((P.nonUniforms G η).card : ℝ) ≤ (t : ℝ) ^ 2 * η := by
          refine (show ((P.nonUniforms G η).card : ℝ) ≤ ((t * (t - 1) : ℕ) : ℝ) * η from
            hPreg).trans ?_
          have h4 : ((t * (t - 1) : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
            rw [sq]; exact_mod_cast Nat.mul_le_mul_left t (Nat.sub_le t 1)
          gcongr
        have h5 : (Ed.card : ℝ) ≤ (P.nonUniforms G η).card + Lo.card := by exact_mod_cast h2
        linarith
      -- the sparse pairs
      have hLoP : Lo ⊆ P.parts.offDiag := (Finset.filter_subset _ _).trans
        (Finset.offDiag_mono hU)
      have hLosymm : ∀ i ∈ Lo, i.swap ∈ Lo := by
        rintro ⟨p, q⟩ hi
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hi
        obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.1 h1
        refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hq, hp, hpq.symm⟩, ?_⟩
        change (G.edgeDensity q p : ℝ) < d
        rwa [SimpleGraph.edgeDensity_comm]
      set F := Lo.biUnion fun i => rect i.1 i.2 with hF
      have hcF : 2 * (F.card : ℝ) = ∑ i ∈ Lo, ((i.1.card : ℝ) * i.2.card) := by
        have := two_mul_rect_count P Lo hLoP hLosymm fun _ => True
        simp only [Finset.filter_true, Finset.card_product] at this
        exact_mod_cast this
      have hcE : 2 * (eIn G F : ℝ) = ∑ i ∈ Lo, ((G.interedges i.1 i.2).card : ℝ) := by
        have h1 := two_mul_rect_count P Lo hLoP hLosymm fun e => e ∈ G.edgeSet
        have h2 : ∀ i ∈ Lo, ((i.1 ×ˢ i.2).filter fun a => s(a.1, a.2) ∈ G.edgeSet).card =
            (G.interedges i.1 i.2).card := fun i _ => by
          rw [SimpleGraph.interedges_def]; congr 1
        rw [Finset.sum_congr rfl h2] at h1
        have h3 : eIn G F = (F.filter fun e => e ∈ G.edgeSet).card := by
          unfold eIn; congr
        rw [h3]
        exact_mod_cast h1
      have hsparse : (eIn G F : ℝ) ≤ d * F.card := by
        have h1 : ∑ i ∈ Lo, ((G.interedges i.1 i.2).card : ℝ) ≤
            ∑ i ∈ Lo, d * ((i.1.card : ℝ) * i.2.card) := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hi
          obtain ⟨hp, hq, -⟩ := Finset.mem_offDiag.1 h1
          have hp0 : (0 : ℝ) < i.1.card :=
            hs0.trans_le (by exact_mod_cast (hsize _ (hU hp)).1)
          have hq0 : (0 : ℝ) < i.2.card :=
            hs0.trans_le (by exact_mod_cast (hsize _ (hU hq)).1)
          have h4 : ((G.edgeDensity i.1 i.2 : ℚ) : ℝ) =
              (G.interedges i.1 i.2).card / (i.1.card * i.2.card) := by
            unfold SimpleGraph.edgeDensity Rel.edgeDensity SimpleGraph.interedges
            push_cast; rfl
          rw [h4, div_lt_iff₀ (by positivity)] at h3
          exact h3.le
        rw [← Finset.mul_sum, ← hcE, ← hcF] at h1
        linarith
      have hLoc : Lo.card ≤ Tr ^ 2 := by
        calc Lo.card ≤ P.parts.offDiag.card := Finset.card_le_card hLoP
          _ ≤ t * t := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
          _ ≤ Tr ^ 2 := by rw [sq]; exact Nat.mul_le_mul hPu hPu
      have hHR := HR (U.biUnion id) Lo hLoc (fun i hi => by
        obtain ⟨hp, hq, -⟩ := Finset.mem_offDiag.1 (Finset.mem_filter.1 hi).1
        exact ⟨Finset.subset_biUnion_of_mem id hp, Finset.subset_biUnion_of_mem id hq⟩) hsparse
      have hSU : ((U.biUnion id).card : ℝ) ≤ U.card * (s + 1) := by
        have : (U.biUnion id).card ≤ U.card * (s + 1) :=
          Finset.card_biUnion_le_card_mul _ _ _ fun p hp => (hsize p (hU hp)).2
        exact_mod_cast this
      have hLos : (Lo.card : ℝ) * s ^ 2 ≤ 2 * F.card := by
        rw [hcF, ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
        obtain ⟨hp, hq, -⟩ := Finset.mem_offDiag.1 (Finset.mem_filter.1 hi).1
        have h1 : (s : ℝ) ≤ i.1.card := by exact_mod_cast (hsize _ (hU hp)).1
        have h2 : (s : ℝ) ≤ i.2.card := by exact_mod_cast (hsize _ (hU hq)).1
        rw [sq]; gcongr
      have hh1 : 0 < 1 - h2 d := by linarith
      have hlam : 2 * (1 - h2 d)⁻¹ ≤ 2 + ε / 8 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hh1]; exact lam_aux hε hε1 hh
      have h32 : L ^ (3 / 2 : ℝ) = L * L ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL0, Real.rpow_one]
      have hFle : (F.card : ℝ) ≤ (1 - h2 d)⁻¹ * (U.card * (s + 1) * L + L * L ^ (1 / 2 : ℝ)) := by
        rw [inv_mul_eq_div, le_div_iff₀ hh1, mul_comm]
        refine hHR.trans ?_
        rw [h32]; gcongr
      have := degree_numerics (u := U.card) (s := s) (t := t) (L := L) (M := M) (ε := ε) (η := η)
        (lam := (1 - h2 d)⁻¹) (E := Ed.card) (Lo := Lo.card) (r := L ^ (1 / 2 : ℝ))
        hu1 hs0 hL0 (by linarith) hε hε1 hη.le hEdle hlam (inv_nonneg.2 hh1.le)
        (by linarith) (by positivity) hlg (hts.trans hcard) hηM hs40 hrL
      linarith
  obtain ⟨c, hc1, hc2⟩ := exists_coloring H hHs Dg P.parts hdeg
  -- pack every colour class
  set zn := ⌈τ * s⌉₊ with hzn
  set θ := η * (s + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hd2 : (0 : ℝ) ≤ d / 2 := by positivity
  have hz : (b : ℝ) * θ < zn * (d / 2) ^ b := by
    have h1 : (0 : ℝ) < (d / 2) ^ b := by positivity
    have h2 : τ * s ≤ zn := Nat.le_ceil _
    calc (b : ℝ) * θ ≤ b * (η * (2 * s)) := by rw [hθ]; gcongr; linarith
      _ = 4 * b * η * s / 2 := by ring
      _ ≤ τ * (d / 2) ^ b * s / 2 := by gcongr
      _ < τ * (d / 2) ^ b * s := half_lt_self (by positivity)
      _ = τ * s * (d / 2) ^ b := by ring
      _ ≤ _ := by gcongr
  let J : ℕ → Finset (Finset α) := fun i => P.parts.filter fun p => c p = i
  have hJ : ∀ i ∈ Finset.range (Dg + 1), CliquePartition G ((J i).biUnion id)
      (((J i).card / b + 1) * s + (J i).card * (zn + 1)) b := by
    intro i _
    refine pack_family hθ0.le hd2 (by linarith) hb hz s id (J i).card (J i) le_rfl ?_ ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨hp, hcp⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq, hcq⟩ := Finset.mem_filter.1 hq
      have hnH : ¬ H p q := fun h => hc2 p hp q hq hpq h (hcp.trans hcq.symm)
      have hun : G.IsUniform η p q := by
        by_contra h; exact hnH ⟨hpq, Or.inl h⟩
      have hde : d ≤ (G.edgeDensity p q : ℝ) := by
        by_contra! h; exact hnH ⟨hpq, Or.inr h⟩
      have hsz : ∀ p ∈ P.parts, (p.card : ℝ) * η ≤ θ := fun p hp => by
        have : (p.card : ℝ) ≤ s + 1 := by exact_mod_cast (hsize p hp).2
        rw [hθ, mul_comm]; gcongr
      exact goodPair_of_uniform hη hηd hun hde hθ0 (hsz p hp) (hsz q hq)
    · intro p hp q hq hpq
      exact hdisj p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq
    · exact fun p hp => hsize p (Finset.mem_filter.1 hp).1
  have hcp := cp_biUnion (Finset.range (Dg + 1)) (fun i => (J i).biUnion id) _ hJ
  have hU : (Finset.range (Dg + 1)).biUnion (fun i => (J i).biUnion id) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x => ?_
    have hx : x ∈ P.parts.biUnion id := by rw [P.biUnion_parts]; exact Finset.mem_univ _
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.1 hx
    exact Finset.mem_biUnion.2 ⟨c p, Finset.mem_range.2 (hc1 p hp),
      Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩, hxp⟩⟩
  rw [hU] at hcp
  refine ⟨_, ?_, hcp⟩
  have hsumJ : ∑ i ∈ Finset.range (Dg + 1), (J i).card = t := by
    rw [ht, Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.range (Dg + 1))]
    intro p hp
    exact Finset.mem_coe.2 (Finset.mem_range.2 (hc1 p (Finset.mem_coe.1 hp)))
  have hsumJR : ∑ i ∈ Finset.range (Dg + 1), ((J i).card : ℝ) = t := by exact_mod_cast hsumJ
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hzle : (zn : ℝ) ≤ τ * s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hDle : (Dg : ℝ) * s ≤ (2 + 3 * ε / 8) * L := by
    have := Nat.floor_le hΔ0
    rwa [← hDg, le_div_iff₀ hs0] at this
  push_cast
  calc ∑ i ∈ Finset.range (Dg + 1),
        ((((J i).card / b : ℕ) + 1 : ℝ) * s + (J i).card * ((zn : ℝ) + 1))
      ≤ ∑ i ∈ Finset.range (Dg + 1),
        (((J i).card : ℝ) * (s / b + (τ * s + 2)) + s) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (((J i).card / b : ℕ) : ℝ) ≤ (J i).card / b := Nat.cast_div_le
        have h2 : ((J i).card : ℝ) * ((zn : ℝ) + 1) ≤ (J i).card * (τ * s + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        have h3 := mul_le_mul_of_nonneg_right h1 hs0.le
        have h4 : ((J i).card : ℝ) / b * s = (J i).card * (s / b) := by ring
        rw [h4] at h3
        nlinarith
    _ = t * s / b + τ * (t * s) + 2 * t + Dg * s + s := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumJR, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        push_cast; ring
    _ ≤ (2 + ε) * L := by
        have htsM := hts.trans hcard
        have e1 : (t : ℝ) * s / b ≤ ε / 16 * L := by
          calc _ ≤ M * L / b := by gcongr
            _ = M / b * L := by ring
            _ ≤ _ := by gcongr
        have e2 : τ * ((t : ℝ) * s) ≤ ε / 16 * L := by
          calc _ ≤ τ * (M * L) := by gcongr
            _ = τ * M * L := by ring
            _ ≤ _ := by gcongr
        have e3 : (s : ℝ) ≤ ε / 16 * L := by
          have ht00 : (0 : ℝ) < t0 := by exact_mod_cast ht0
          have h1 : (t0 : ℝ) * s ≤ M * L := by
            have : (t0 : ℝ) ≤ t := by exact_mod_cast hPl
            exact (mul_le_mul_of_nonneg_right this hs0.le).trans htsM
          calc (s : ℝ) ≤ M * L / t0 := by rw [le_div_iff₀ ht00, mul_comm]; exact h1
            _ = M / t0 * L := by ring
            _ ≤ _ := by gcongr
        nlinarith

end core

section transfer
variable {V : Type*} [DecidableEq V]

lemma rect_map {α : Type*} [DecidableEq α] (e : α ↪ V) (X Y : Finset α) :
    rect (X.map e) (Y.map e) = (rect X Y).image (Sym2.map e) := by
  ext w
  induction w using Sym2.ind with
  | _ u v =>
    rw [mem_rect]
    simp only [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨h, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ | ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩⟩
      · exact ⟨s(x, y), mem_rect.2 ⟨fun h' => h (by rw [h']), Or.inl ⟨hx, hy⟩⟩, by simp⟩
      · exact ⟨s(y, x), mem_rect.2 ⟨fun h' => h (by rw [h']), Or.inr ⟨hx, hy⟩⟩, by simp⟩
    · rintro ⟨w, hw, hwe⟩
      induction w using Sym2.ind with
      | _ x y =>
        rw [mem_rect] at hw
        rw [Sym2.map_mk] at hwe
        rcases Sym2.eq_iff.1 hwe with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨by rw [← h1, ← h2]; exact e.injective.ne hw.1, ?_⟩
          rcases hw.2 with h | h
          · exact Or.inl ⟨⟨x, h.1, h1⟩, ⟨y, h.2, h2⟩⟩
          · exact Or.inr ⟨⟨y, h.1, h2⟩, ⟨x, h.2, h1⟩⟩
        · refine ⟨by rw [← h1, ← h2]; exact (e.injective.ne hw.1).symm, ?_⟩
          rcases hw.2 with h | h
          · exact Or.inr ⟨⟨x, h.1, h1⟩, ⟨y, h.2, h2⟩⟩
          · exact Or.inl ⟨⟨y, h.1, h2⟩, ⟨x, h.2, h1⟩⟩

lemma eIn_map {α : Type*} [DecidableEq α] (e : α ↪ V) (G : SimpleGraph V) (F : Finset (Sym2 α)) :
    eIn G (F.image (Sym2.map e)) = eIn (G.comap e) F := by
  classical
  unfold eIn
  rw [Finset.filter_image, Finset.card_image_of_injective _ (Sym2.map.injective e.injective)]
  congr 1
  ext w
  induction w using Sym2.ind with
  | _ x y => simp

lemma cp_of_comap {S : Finset V} {G : SimpleGraph V} {Q B : ℕ}
    (h : CliquePartition (G.comap (Subtype.val : S → V)) Finset.univ Q B) :
    CliquePartition G S Q B := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨fun v => if hv : v ∈ S then f ⟨v, hv⟩ else 0, fun v hv => ?_, fun i => ?_⟩
  · simp only [dite_eq_left hv]; exact h1 _ (Finset.mem_univ _)
  · have hmem : ∀ v, v ∈ (S.filter fun v => (if hv : v ∈ S then f ⟨v, hv⟩ else 0) = i) →
        ∃ hv : v ∈ S, f ⟨v, hv⟩ = i := by
      intro v hv
      obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
      exact ⟨hv, by rwa [dite_eq_left hv] at hv'⟩
    constructor
    · intro u hu v hv huv
      obtain ⟨hu, hu'⟩ := hmem u (Finset.mem_coe.1 hu)
      obtain ⟨hv, hv'⟩ := hmem v (Finset.mem_coe.1 hv)
      exact (h2 i).1 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ ⟨u, hu⟩, hu'⟩))
        (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ ⟨v, hv⟩, hv'⟩))
        fun h => huv (congrArg Subtype.val h)
    · refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun x : S => f x = i).map
        (Function.Embedding.subtype _)) fun v hv => ?_) (by rw [Finset.card_map]; exact (h2 i).2)
      obtain ⟨hv, hv'⟩ := hmem v hv
      exact Finset.mem_map.2 ⟨⟨v, hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv'⟩, rfl⟩

end transfer

/-- **Proposition 1.** Uniform partition of `O(log n)`-sets into `(2+ε) log₂ n` cliques of
bounded size. -/
theorem clique_partition_whp {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ B : ℕ, 1 ≤ B ∧ Whp half (fun n G => ∀ S : Finset (Fin n), (S.card : ℝ) ≤ M * lg n →
      ∃ Q : ℕ, (Q : ℝ) ≤ (2 + ε) * lg n ∧ CliquePartition G S Q B) := by
  -- density threshold
  obtain ⟨d, hd0, hd4, hh⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 / 4 ∧ h2 d ≤ ε / 32 := by
    have hcont : Continuous h2 := Real.binEntropy_continuous.div_const _
    have h1 : ∀ᶠ x in nhds (0 : ℝ), h2 x < ε / 32 := by
      refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
      rw [h2_zero]; positivity
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (r / 2) (1 / 8), by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num),
      (hball ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨b0, hb0⟩ := exists_nat_ge (16 * M / ε)
  set b := b0 + 1 with hb
  have hbM : M / b ≤ ε / 16 := by
    have : 16 * M / ε ≤ b := by rw [hb]; push_cast; linarith
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  set τ := ε / (16 * M) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτM : τ * M ≤ ε / 16 := le_of_eq (by rw [hτ]; field_simp)
  have hbR : (0 : ℝ) < b := by positivity
  set η := min (d / 2) (min (ε / (8 * M ^ 2)) (τ * (d / 2) ^ b / (4 * b))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ d / 2 := min_le_left _ _
  have hη2 : η * M ^ 2 ≤ ε / 8 := by
    have : η ≤ ε / (8 * M ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    calc _ ≤ ε / (8 * M ^ 2) * M ^ 2 := by gcongr
      _ = _ := by field_simp
  have hη3 : 4 * b * η ≤ τ * (d / 2) ^ b := by
    have : η ≤ τ * (d / 2) ^ b / (4 * b) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set Tr := SzemerediRegularity.bound η b with hTr
  refine ⟨b, by omega, (rect_whp hM (Tr ^ 2) hd0.le (by linarith)).mono ?_⟩
  have hroot : ∀ᶠ x : ℝ in atTop, 40 * x ^ (1 / 2 : ℝ) ≤ ε * x := by
    exact ev_sqrt 40 hε
  filter_upwards [tendsto_lg.eventually hroot,
    tendsto_lg.eventually_ge_atTop ((Tr : ℝ) * (40 / ε + 1)),
    tendsto_lg.eventually_ge_atTop (16 * (Tr : ℝ) / ε), tendsto_lg.eventually_ge_atTop (b : ℝ),
    eventually_ge_atTop 2] with n h1 h2' h3 h4 hn G hG S hS
  classical
  have hL := one_le_lg hn
  rcases le_or_gt (S.card : ℝ) (2 * lg n) with hsm | hlg
  · exact ⟨S.card, by nlinarith, (cp_singletons G S).mono le_rfl (by omega)⟩
  have hSpos : 0 < S.card := by
    have : (0 : ℝ) < S.card := by linarith
    exact_mod_cast this
  haveI : Nonempty S := (Finset.card_pos.1 hSpos).to_subtype
  have hc : Fintype.card S = S.card := Fintype.card_coe S
  have := cp_core (G.comap (Subtype.val : S → Fin n)) (L := lg n) (M := M) (ε := ε) (d := d)
    (η := η) (τ := τ) (t0 := b) (b := b) hL hM hε hε1 hd0 hh (by linarith) hη0 hη1 hη2 (by omega)
    hbM (by omega) hbM hτ0 hτM hη3 (by rw [hc]; exact hS)
    (by rw [hc]; have : (b : ℝ) ≤ S.card := by linarith
        exact_mod_cast this)
    (by rw [hc]; linarith)
    (by rw [div_le_iff₀ hε] at h3; linarith) h1 (by
      intro S' I hI hsub he
      let e : S ↪ Fin n := Function.Embedding.subtype _
      have hbi : (I.biUnion fun i => rect (i.1.map e) (i.2.map e)) =
          (I.biUnion fun i => rect i.1 i.2).image (Sym2.map e) := by
        rw [Finset.biUnion_image]
        exact Finset.biUnion_congr rfl fun i _ => rect_map e i.1 i.2
      have hcI : (I.biUnion fun i => rect (i.1.map e) (i.2.map e)).card =
          (I.biUnion fun i => rect i.1 i.2).card := by
        rw [hbi, Finset.card_image_of_injective _ (Sym2.map.injective e.injective)]
      have h5 := hG.apply (S := S'.map e) (by
          rw [Finset.card_map]
          have : S'.card ≤ S.card := by
            rw [← hc]; exact Finset.card_le_univ S'
          exact le_trans (by exact_mod_cast this) hS) I hI (fun i => i.1.map e) (fun i => i.2.map e)
        (fun i hi => ⟨Finset.map_subset_map.2 (hsub i hi).1, Finset.map_subset_map.2 (hsub i hi).2⟩)
        (by rw [hcI, hbi, eIn_map]; exact he)
      rwa [hcI, Finset.card_map] at h5)
  obtain ⟨Q, hQ, hcp⟩ := this
  exact ⟨Q, hQ, cp_of_comap hcp⟩

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
