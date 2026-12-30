import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Packing

/-!
# Lemma 2: weight-monotone column deletion

For `m ≥ 2`, `N ≥ 1`, `1 ≤ w ≤ N-1`, `p = w/N`, `N' = N - w` and `δ > 0`,
`T(N,m,w) ≤ max(m, (p+δ)/δ · (1 + N' · max_{1 ≤ w' ≤ min(⌊(p+δ)N'⌋, N')} T(N', m-1, w')))`
(an empty maximum is `0`).
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Finset Real

lemma IsDisjunctFam.mono {N m : ℕ} {H H' : Finset (Finset (Fin N))} (hH : IsDisjunctFam m H)
    (hsub : H' ⊆ H) : IsDisjunctFam m H' := by
  intro A hA S hS hSc
  exact hH A (hsub hA) S (hS.trans (erase_subset_erase A hsub)) hSc

/-- Coordinate-wise double counting:
`∑_{x,y ∈ H} |y \ x| = ∑_i c_i (|H| - c_i)` with `c_i = #{A ∈ H : i ∈ A}`. -/
lemma sum_sum_card_sdiff {N : ℕ} (H : Finset (Finset (Fin N))) :
    ∑ x ∈ H, ∑ y ∈ H, ((y \ x).card : ℝ) =
      ∑ i : Fin N, ((H.filter (fun A => i ∈ A)).card : ℝ) *
        ((H.card : ℝ) - (H.filter (fun A => i ∈ A)).card) := by
  classical
  have hcard : ∀ x y : Finset (Fin N), ((y \ x).card : ℝ) =
      ∑ i : Fin N, (if i ∈ y then (1 : ℝ) else 0) * (if i ∉ x then (1 : ℝ) else 0) := by
    intro x y
    have : y \ x = univ.filter (fun i => i ∈ y ∧ i ∉ x) := by
      ext i; simp [mem_sdiff]
    rw [this, card_filter, Nat.cast_sum]
    apply sum_congr rfl; intro i _
    rw [ite_zero_mul_ite_zero, one_mul]; split_ifs <;> simp
  simp_rw [hcard]
  have inner : ∀ x ∈ H, ∑ y ∈ H, ∑ i : Fin N, (if i ∈ y then (1 : ℝ) else 0) *
      (if i ∉ x then (1 : ℝ) else 0) = ∑ i : Fin N, ∑ y ∈ H, (if i ∈ y then (1 : ℝ) else 0) *
      (if i ∉ x then (1 : ℝ) else 0) := fun x _ => sum_comm
  rw [sum_congr rfl inner, sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [← sum_mul]
  rw [← mul_sum]
  have h1 : ∑ y ∈ H, (if i ∈ y then (1 : ℝ) else 0) = ((H.filter (fun A => i ∈ A)).card : ℝ) := by
    rw [card_filter, Nat.cast_sum]; apply sum_congr rfl; intro y _; split_ifs <;> simp
  have h2 : ∑ x ∈ H, (if i ∉ x then (1 : ℝ) else 0) =
      (H.card : ℝ) - (H.filter (fun A => i ∈ A)).card := by
    have e := card_filter_add_card_filter_not (s := H) (fun A => i ∈ A)
    have e' : ((H.filter (fun A => i ∈ A)).card : ℝ) + (H.filter (fun A => ¬ i ∈ A)).card =
        H.card := by exact_mod_cast e
    rw [← e', add_sub_cancel_left, card_filter, Nat.cast_sum]
    apply sum_congr rfl; intro y _; split_ifs <;> simp
  rw [h1, h2]

lemma sum_card_filter_mem {N w : ℕ} (H : Finset (Finset (Fin N))) (hw : ∀ A ∈ H, A.card = w) :
    ∑ i : Fin N, ((H.filter (fun A => i ∈ A)).card : ℝ) = (H.card : ℝ) * w := by
  classical
  have : ∑ i : Fin N, ((H.filter (fun A => i ∈ A)).card : ℝ) =
      ∑ A ∈ H, ((A.card : ℕ) : ℝ) := by
    simp_rw [card_filter, Nat.cast_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro A _
    rw [← Nat.cast_sum, ← card_filter]
    congr 2; ext; simp
  rw [this, sum_congr rfl (fun A hA => by rw [hw A hA]), sum_const, nsmul_eq_mul]

/-- Average residual weight: `∑_{x,y} |y \ x| ≤ |H|² w (N - w)/N`. -/
lemma sum_sum_card_sdiff_le {N w : ℕ} (hN : 1 ≤ N) (H : Finset (Finset (Fin N)))
    (hw : ∀ A ∈ H, A.card = w) :
    ∑ x ∈ H, ∑ y ∈ H, ((y \ x).card : ℝ) ≤ (H.card : ℝ) ^ 2 * w * (N - w) / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sum_sum_card_sdiff]
  set c : Fin N → ℝ := fun i => ((H.filter (fun A => i ∈ A)).card : ℝ) with hc
  have hsum : ∑ i, c i = (H.card : ℝ) * w := sum_card_filter_mem H hw
  have hcs : (∑ i, c i) ^ 2 ≤ (N : ℝ) * ∑ i, c i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := c)
    simpa [card_univ, Fintype.card_fin] using this
  have hexp : ∑ i, c i * ((H.card : ℝ) - c i) = (H.card : ℝ) * ∑ i, c i - ∑ i, c i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  show ∑ i, c i * ((H.card : ℝ) - c i) ≤ _
  rw [hexp, hsum]
  rw [hsum] at hcs
  rw [le_div_iff₀ hN0]
  nlinarith

/-- The residual map `y ↦ y \ x` transported to `Fin (N - |x|)`. -/
noncomputable def residual {N : ℕ} (x : Finset (Fin N)) (e : {i // i ∉ x} ≃ Fin (N - x.card))
    (y : Finset (Fin N)) : Finset (Fin (N - x.card)) :=
  (y.subtype (fun i => i ∉ x)).map e.toEmbedding

lemma card_residual {N : ℕ} (x : Finset (Fin N)) (e : {i // i ∉ x} ≃ Fin (N - x.card))
    (y : Finset (Fin N)) : (residual x e y).card = (y \ x).card := by
  unfold residual
  rw [card_map, card_subtype]
  congr 1; ext i; simp [mem_sdiff]

lemma mem_residual {N : ℕ} {x : Finset (Fin N)} {e : {i // i ∉ x} ≃ Fin (N - x.card)}
    {y : Finset (Fin N)} {i : Fin N} (hi : i ∉ x) :
    e ⟨i, hi⟩ ∈ residual x e y ↔ i ∈ y := by
  unfold residual
  rw [mem_map_equiv]
  simp [mem_subtype]

lemma residual_eq_iff {N : ℕ} {x : Finset (Fin N)} {e : {i // i ∉ x} ≃ Fin (N - x.card)}
    {y₁ y₂ : Finset (Fin N)} (h : residual x e y₁ = residual x e y₂) : y₁ ⊆ x ∪ y₂ := by
  intro i hi
  by_cases hix : i ∈ x
  · exact mem_union_left _ hix
  · apply mem_union_right
    have : e ⟨i, hix⟩ ∈ residual x e y₁ := (mem_residual hix).mpr hi
    rw [h] at this
    exact (mem_residual hix).mp this

/-- **Lemma 2 (weight-monotone column deletion).** -/
theorem deletion {N m w : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) (hw1 : 1 ≤ w) (hwN : w ≤ N - 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (Tcw N m w : ℝ) ≤ max (m : ℝ) (((w : ℝ) / N + δ) / δ *
      (1 + ((N - w : ℕ) : ℝ) * (((Icc 1 (min ⌊((w : ℝ) / N + δ) * ((N - w : ℕ) : ℝ)⌋₊ (N - w))).sup
        (fun w' => Tcw (N - w) (m - 1) w') : ℕ) : ℝ))) := by
  classical
  set p : ℝ := (w : ℝ) / N with hp
  set N' : ℕ := N - w with hN'
  set W : ℕ := ⌊(p + δ) * (N' : ℝ)⌋₊ with hW
  set Wst : ℕ := min W N' with hWst
  set sup' : ℕ := (Icc 1 Wst).sup (fun w' => Tcw N' (m - 1) w') with hsup
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN'pos : 1 ≤ N' := by omega
  have hN'0 : (0 : ℝ) < N' := by exact_mod_cast hN'pos
  have hp0 : 0 ≤ p := by positivity
  have hpd : 0 < p + δ := by linarith
  have hN'r : (N' : ℝ) = N - w := by rw [hN', Nat.cast_sub (by omega)]
  have hpN' : (w : ℝ) * (N - w) / N = p * N' := by rw [hN'r, hp]; field_simp
  obtain ⟨H, hwH, hH, hcard⟩ := exists_Tcw N m w
  rw [← hcard]
  by_cases hT : H.card ≤ m
  · exact le_max_of_le_left (by exact_mod_cast hT)
  push_neg at hT
  apply le_max_of_le_right
  set T := H.card with hTdef
  have hT0 : (0 : ℝ) < T := by have : 0 < T := by omega
                               exact_mod_cast this
  -- choose x* with small residual sum
  have havg := sum_sum_card_sdiff_le hN H hwH
  have hne : H.Nonempty := card_pos.mp (by omega)
  have hle : ∑ x ∈ H, ∑ y ∈ H, ((y \ x).card : ℝ) ≤ ∑ x ∈ H, ((T : ℝ) * p * N') := by
    rw [sum_const, nsmul_eq_mul]
    calc _ ≤ (T : ℝ) ^ 2 * w * (N - w) / N := havg
      _ = T * (T * (w * (N - w) / N)) := by ring
      _ = T * (T * p * N') := by rw [hpN']; ring
  obtain ⟨x, hxH, hx⟩ := exists_le_of_sum_le hne hle
  have hxc : x.card = w := hwH x hxH
  have hcardc : Fintype.card {i // i ∉ x} = N - x.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let e : {i // i ∉ x} ≃ Fin (N - x.card) := Fintype.equivFinOfCardEq hcardc
  -- the good subfamily
  set G := (H.erase x).filter (fun y => (y \ x).card ≤ W) with hG
  set Gc := (H.erase x).filter (fun y => ¬ (y \ x).card ≤ W) with hGc
  have hGGc : (G.card : ℝ) + Gc.card = T - 1 := by
    have := card_filter_add_card_filter_not (s := H.erase x) (fun y => (y \ x).card ≤ W)
    rw [card_erase_of_mem hxH] at this
    have h1 : 1 ≤ T := by omega
    have : ((G.card + Gc.card : ℕ) : ℝ) = ((T - 1 : ℕ) : ℝ) := by rw [this]
    rw [Nat.cast_add, Nat.cast_sub h1] at this
    simpa using this
  -- Markov
  have hbig : ∀ y ∈ Gc, (p + δ) * N' < ((y \ x).card : ℝ) := by
    intro y hy
    have h := (mem_filter.mp hy).2
    push_neg at h
    have : (W : ℝ) + 1 ≤ (y \ x).card := by exact_mod_cast h
    have hfl := Nat.lt_floor_add_one ((p + δ) * (N' : ℝ))
    rw [← hW] at hfl
    linarith
  have hmarkov : (Gc.card : ℝ) * ((p + δ) * N') ≤ T * p * N' := by
    calc (Gc.card : ℝ) * ((p + δ) * N') = ∑ y ∈ Gc, ((p + δ) * N') := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Gc, ((y \ x).card : ℝ) := sum_le_sum (fun y hy => (hbig y hy).le)
      _ ≤ ∑ y ∈ H, ((y \ x).card : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro y hy; exact mem_of_mem_erase (mem_filter.mp hy).1
          · intro _ _ _; positivity
      _ ≤ T * p * N' := hx
  have hGlow : (T : ℝ) * δ ≤ (p + δ) * (1 + G.card) := by
    have h1 : (Gc.card : ℝ) * (p + δ) ≤ T * p := by
      have := hmarkov
      have h2 : (Gc.card : ℝ) * ((p + δ) * N') = (Gc.card * (p + δ)) * N' := by ring
      have h3 : (T : ℝ) * p * N' = (T * p) * N' := by ring
      rw [h2, h3] at this
      exact le_of_mul_le_mul_right this hN'0
    have hGc : (Gc.card : ℝ) = T - 1 - G.card := by linarith
    rw [hGc] at h1
    nlinarith
  -- the residual family
  set R := G.image (residual x e) with hR
  have hinj : Set.InjOn (residual x e) G := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne12
    have hy₁H : y₁ ∈ H := mem_of_mem_erase (mem_filter.mp hy₁).1
    have hy₂H : y₂ ∈ H := mem_of_mem_erase (mem_filter.mp hy₂).1
    have hx1 : x ≠ y₁ := fun h => by rw [← h] at hy₁; exact (notMem_erase x H) (mem_filter.mp hy₁).1
    have hcov := residual_eq_iff heq
    apply not_cover_of_disjunct hH hy₁H (by rw [card_erase_of_mem hy₁H]; omega)
      (B := {x, y₂})
    · intro B hB
      rw [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact mem_erase.mpr ⟨hx1, hxH⟩
      · exact mem_erase.mpr ⟨fun h => hne12 h.symm, hy₂H⟩
    · exact (card_le_two).trans hm
    · intro i hi
      rcases mem_union.mp (hcov hi) with h | h
      · exact mem_sup.mpr ⟨x, by simp, h⟩
      · exact mem_sup.mpr ⟨y₂, by simp, h⟩
  have hRcard : R.card = G.card := card_image_of_injOn hinj
  have hRdisj : IsDisjunctFam (m - 1) R := by
    intro A hA S hS hSc hcov
    obtain ⟨y₀, hy₀G, rfl⟩ := mem_image.mp hA
    have hy₀H : y₀ ∈ H := mem_of_mem_erase (mem_filter.mp hy₀G).1
    have hx0 : x ≠ y₀ := fun h => by rw [← h] at hy₀G; exact (notMem_erase x H) (mem_filter.mp hy₀G).1
    -- pull back S
    have hpull : ∀ B ∈ S, ∃ y ∈ G.erase y₀, residual x e y = B := by
      intro B hB
      have hB' := hS hB
      obtain ⟨y, hyG, rfl⟩ := mem_image.mp (mem_of_mem_erase hB')
      refine ⟨y, mem_erase.mpr ⟨?_, hyG⟩, rfl⟩
      rintro rfl; exact (ne_of_mem_erase hB') rfl
    choose! g hg using hpull
    set S0 := S.image g with hS0
    have hS0sub : S0 ⊆ G.erase y₀ := by
      intro y hy; obtain ⟨B, hB, rfl⟩ := mem_image.mp hy; exact (hg B hB).1
    apply not_cover_of_disjunct hH hy₀H (by rw [card_erase_of_mem hy₀H]; omega)
      (B := insert x S0)
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact mem_erase.mpr ⟨hx0, hxH⟩
      · have := hS0sub hB
        exact mem_erase.mpr ⟨ne_of_mem_erase this,
          mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase this)).1⟩
    · calc (insert x S0).card ≤ S0.card + 1 := card_insert_le _ _
        _ ≤ S.card + 1 := by
            have := card_image_le (s := S) (f := g); rw [← hS0] at this; omega
        _ = m := by omega
    · intro i hi
      by_cases hix : i ∈ x
      · exact mem_sup.mpr ⟨x, mem_insert_self _ _, hix⟩
      · have h1 : e ⟨i, hix⟩ ∈ residual x e y₀ := (mem_residual hix).mpr hi
        obtain ⟨B, hB, hiB⟩ := mem_sup.mp (hcov h1)
        have hgB := hg B hB
        rw [← hgB.2] at hiB
        have hi' : i ∈ g B := (mem_residual hix).mp hiB
        exact mem_sup.mpr ⟨g B, mem_insert_of_mem (mem_image_of_mem g hB), hi'⟩
  -- weights of residual sets
  have hRw : ∀ B ∈ R, B.card ∈ Icc 1 Wst := by
    intro B hB
    obtain ⟨y, hyG, rfl⟩ := mem_image.mp hB
    rw [card_residual, mem_Icc]
    have hyH : y ∈ H := mem_of_mem_erase (mem_filter.mp hyG).1
    have hyx : y ≠ x := ne_of_mem_erase (mem_filter.mp hyG).1
    refine ⟨?_, le_min (mem_filter.mp hyG).2 ?_⟩
    · rw [Nat.one_le_iff_ne_zero]
      intro h0
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
      exact hyx (eq_of_subset_of_card_le h0 (by rw [hwH y hyH, hxc]))
    · calc (y \ x).card ≤ (univ \ x).card := card_le_card (sdiff_subset_sdiff (subset_univ _) le_rfl)
        _ = N' := by rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, hxc]
  -- pigeonhole over weights
  have hRle : R.card ≤ N' * sup' := by
    have hsplit : R.card = ∑ w' ∈ Icc 1 Wst, (R.filter (fun B => B.card = w')).card :=
      card_eq_sum_card_fiberwise (f := fun B => B.card) (fun B hB => hRw B hB)
    rw [hsplit]
    have hxcN : N - x.card = N' := by rw [hxc]
    calc ∑ w' ∈ Icc 1 Wst, (R.filter (fun B => B.card = w')).card
        ≤ ∑ w' ∈ Icc 1 Wst, sup' := by
          apply sum_le_sum
          intro w' hw'
          have hsub := (R.filter (fun B => B.card = w'))
          have hle1 : (R.filter (fun B => B.card = w')).card ≤ Tcw (N - x.card) (m - 1) w' :=
            card_le_Tcw (fun B hB => (mem_filter.mp hB).2) (hRdisj.mono (filter_subset _ _))
          have hle2 : Tcw (N - x.card) (m - 1) w' = Tcw N' (m - 1) w' := by rw [hxcN]
          exact (hle1.trans hle2.le).trans (le_sup (f := fun w' => Tcw N' (m - 1) w') hw')
      _ = (Icc 1 Wst).card * sup' := by rw [sum_const, smul_eq_mul]
      _ ≤ N' * sup' := by
          apply Nat.mul_le_mul_right
          rw [Nat.card_Icc]; omega
  have hGle : (G.card : ℝ) ≤ N' * sup' := by
    rw [← hRcard]; exact_mod_cast hRle
  -- conclude
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  calc (T : ℝ) * δ ≤ (p + δ) * (1 + G.card) := hGlow
    _ ≤ (p + δ) * (1 + N' * sup') := by
        apply mul_le_mul_of_nonneg_left _ hpd.le; linarith

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
