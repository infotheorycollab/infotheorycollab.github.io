import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsBobWasteSum

open scoped BigOperators Classical

/-!
# Bob Off-Path Waste Good-Block Restriction (Theorem 3, eq. (509))

Restricts `bob_waste_single_slot_lower` (eq. (505)) to pairwise disjoint good blocks
`r ∈ goodBlocksSafe`, World-1 single-erasure events `S_r^{(1)}(t*)`, and Bob slots
`tBob ∈ secondHalfBob r`, and applies the conditional `min(S_{<m₀}, 1) · δ ≥ min(S_{<m₀}, 1) - (1 - δ)`
bound to obtain equation (509) of `main.tex`.
-/

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- Rectangle lemma with `Finset` outputs for `(treeProtocol T).prefix` and `transcriptBefore`. -/
theorem simultaneous_prefix_finset_rect_bw {T N k j : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) (hk : k ≤ T)
    (path : Fin k → Bool) (bits : DeliveredBefore mask j → Bool) :
    ∃ (A : Finset (TreeInput T 0)) (B : Finset (TreeInput T 1)),
      ∀ x y, ((treeProtocol T).prefix x y k hk, transcriptBefore s j (x, y)) = (path, bits) ↔ x ∈ A ∧ y ∈ B := by
  obtain ⟨As, Bs, hrect⟩ := simultaneous_prefix_rectangle (treeProtocol T) s hk path bits
  refine ⟨Finset.univ.filter (· ∈ As), Finset.univ.filter (· ∈ Bs), fun x y => ?_⟩
  have hmem := Set.ext_iff.mp hrect (x, y)
  simp only [Set.mem_setOf_eq, Set.mem_prod, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
  rw [Prod.mk.injEq]
  exact (and_congr Iff.rfl funext_iff).trans hmem

/-- Conditional entropy of any joint distribution on finite types is nonnegative. -/
theorem condEntropy_nonneg_bw {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : ProbDist (α × β)) : 0 ≤ condEntropy P := by
  rw [condEntropy_eq_expect]
  exact distExpect_nonneg _ fun _ =>
    Finset.sum_nonneg fun _ _ =>
      Bridge.negPLogP_nonneg ((Finset.single_le_sum (fun x _ => ProbDist.nonneg _ x) (Finset.mem_univ _)).trans_eq (ProbDist.sum_one _))

/-- Sum of Bob's single-slot entropy drops `δ_{k, tBob}` over `k ≥ cutIdx`, `k` odd. -/
noncomputable def bobNewEntropyDrop {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (tBob : ℕ) (xy : TreeInput T 0 × TreeInput T 1) : ℝ :=
  ∑ k : Fin T, if cutIdx strat e tStar xy ≤ k.val ∧ k.val % 2 = 1 then
    deltaBit (strat.noiseless e) k tBob xy
  else 0

theorem aliceMinoritySumBefore_nonneg {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (t : ℕ) (xy : TreeInput T 0 × TreeInput T 1) :
    0 ≤ aliceMinoritySumBefore strat e tStar t xy := by
  unfold aliceMinoritySumBefore
  exact Finset.sum_nonneg fun m _ => by split_ifs; exact bitMinProb_nonneg _ _ _ _; exact le_rfl

/-- `cutIdx strat e tStar xy < T + 2`. -/
theorem cutIdx_lt_add_two {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (xy : TreeInput T 0 × TreeInput T 1) :
    cutIdx strat e tStar xy < T + 2 := by
  unfold cutIdx; dsimp only; split_ifs with h
  · exact Nat.lt_trans (Finset.min' _ h).isLt (by omega)
  · omega

/-- Conditioning key `W(xy) = (x, cutIdx(xy), padded prefix_{< cutIdx}(xy), Π_{< tBob}(xy))`. -/
noncomputable def bobWasteCondKey {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (tBob : ℕ) (xy : TreeInput T 0 × TreeInput T 1) :
    TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (DeliveredBefore e tBob → Bool) :=
  (xy.1, ⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩,
   fun i => if i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
   transcriptBefore (strat.noiseless e) tBob xy)

/-- `cutIdx strat e tStar` is determined by `prefix (min (cutIdx ...) T)` and `transcriptBefore tBob`
whenever `tStar.val ≤ tBob`. -/
theorem cutIdx_eq_of_prefix_and_transcript {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (tBob : ℕ) (hle : tStar.val ≤ tBob)
    (xy1 xy2 : TreeInput T 0 × TreeInput T 1)
    (hpref : (treeProtocol T).prefix xy1.1 xy1.2 (min (cutIdx strat e tStar xy1) T) (min_le_right _ _) =
             (treeProtocol T).prefix xy2.1 xy2.2 (min (cutIdx strat e tStar xy1) T) (min_le_right _ _))
    (htr : transcriptBefore (strat.noiseless e) tBob xy1 = transcriptBefore (strat.noiseless e) tBob xy2) :
    cutIdx strat e tStar xy1 = cutIdx strat e tStar xy2 := by
  have htr_u : ∀ u ≤ tStar.val,
      transcriptBefore (strat.noiseless e) u xy1 = transcriptBefore (strat.noiseless e) u xy2 := by
    intro u hu; funext d
    exact congrFun htr ⟨d.1, lt_of_lt_of_le d.2 (le_trans hu hle)⟩
  have hpref_k : ∀ (k : Fin T), k.val ≤ cutIdx strat e tStar xy1 →
      (treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le =
      (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le := by
    intro k hk; funext i
    have hkmin : k.val ≤ min (cutIdx strat e tStar xy1) T := le_min hk k.isLt.le
    rw [← (treeProtocol T).prefix_castLE xy1.1 xy1.2 hkmin (min_le_right _ _) i,
        ← (treeProtocol T).prefix_castLE xy2.1 xy2.2 hkmin (min_le_right _ _) i, hpref]
  have hhit : ∀ (k : Fin T), k.val ≤ cutIdx strat e tStar xy1 →
      (tStar.val < hitLowSlot (strat.noiseless e) k xy1 ↔ tStar.val < hitLowSlot (strat.noiseless e) k xy2) := by
    intro k hk
    have heq_lt : ∀ u ≤ tStar.val,
        bitCondEntropy (strat.noiseless e) k u ((treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le)
          (transcriptBefore (strat.noiseless e) u xy1) =
        bitCondEntropy (strat.noiseless e) k u ((treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le)
          (transcriptBefore (strat.noiseless e) u xy2) := by
      intro u hu; rw [hpref_k k hk, htr_u u hu]
    have hiff : ∀ xy : TreeInput T 0 × TreeInput T 1,
        tStar.val < hitLowSlot (strat.noiseless e) k xy ↔
        ∀ u ≤ tStar.val, ¬ bitCondEntropy (strat.noiseless e) k u
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore (strat.noiseless e) u xy) ≤ theta0 := by
      intro xy; unfold hitLowSlot; dsimp only
      split_ifs with hne
      · constructor
        · intro hlt u hu hle0
          have hmem : u ∈ (Finset.range (N + 1)).filter (fun u =>
              bitCondEntropy (strat.noiseless e) k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless e) u xy) ≤ theta0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle0⟩
          have hmin := Finset.min'_le _ u hmem
          omega
        · intro hall
          by_contra hle'; push_neg at hle'
          have hmem := Finset.min'_mem _ hne
          exact hall _ hle' (Finset.mem_filter.mp hmem).2
      · constructor
        · intro _ u hu hle0
          exact hne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle0⟩⟩
        · intro _; have := tStar.isLt; omega
    rw [hiff xy1, hiff xy2]
    exact ⟨fun h u hu => by rw [← heq_lt u hu]; exact h u hu,
           fun h u hu => by rw [heq_lt u hu]; exact h u hu⟩
  set S1 := (Finset.univ : Finset (Fin T)).filter fun k =>
    k.val % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless e) k xy1
  set S2 := (Finset.univ : Finset (Fin T)).filter fun k =>
    k.val % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless e) k xy2
  unfold cutIdx; dsimp only
  by_cases h1 : S1.Nonempty
  · rw [dif_pos h1]
    set k1 := S1.min' h1
    have hk1_mem : k1 ∈ S1 := Finset.min'_mem S1 h1
    have hk1_cut : k1.val = cutIdx strat e tStar xy1 := by unfold cutIdx; simp [S1, h1, k1]
    have hk1_S2 : k1 ∈ S2 := by
      rw [Finset.mem_filter] at hk1_mem ⊢
      exact ⟨Finset.mem_univ _, hk1_mem.2.1, (hhit k1 hk1_cut.le).mp hk1_mem.2.2⟩
    have h2 : S2.Nonempty := ⟨k1, hk1_S2⟩
    rw [dif_pos h2]
    have hle2 : (S2.min' h2).val ≤ k1.val := Finset.min'_le S2 k1 hk1_S2
    have hmin2_S1 : S2.min' h2 ∈ S1 := by
      have hm2 := Finset.mem_filter.mp (Finset.min'_mem S2 h2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2.2.1, (hhit (S2.min' h2) (hle2.trans hk1_cut.le)).mpr hm2.2.2⟩
    have hle1 : k1.val ≤ (S2.min' h2).val := Finset.min'_le S1 (S2.min' h2) hmin2_S1
    exact le_antisymm hle1 hle2
  · rw [dif_neg h1]
    have hcut_gt : ∀ k : Fin T, k.val ≤ cutIdx strat e tStar xy1 := by
      intro k; unfold cutIdx; dsimp only; rw [dif_neg h1]; omega
    have h2 : ¬ S2.Nonempty := by
      rintro ⟨k, hk⟩
      have hkm := Finset.mem_filter.mp hk
      exact h1 ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm.2.1, (hhit k (hcut_gt k)).mpr hkm.2.2⟩⟩
    rw [dif_neg h2]

/-- On any rectangle fiber `{x} × Bw` determined by `(prefix mMin = vm, transcriptBefore tBob = π)`
at an unerased slot `tBob`, the sum of Bob's single-slot entropy drops `δ_{k, tBob}` over `k ≥ mMin`
(`k` odd) is at most `H(M_{tBob}) ≤ 1`. -/
theorem path_chain_rule_sum_delta_le_one {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tBob : Fin N) (ht : e tBob = false)
    (mMin : ℕ) (hmMin : mMin ≤ T)
    (vm : Fin mMin → Bool) (π : DeliveredBefore e tBob.val → Bool)
    (Aw : Finset (TreeInput T 0)) (Bw : Finset (TreeInput T 1))
    (x : TreeInput T 0) (hxAw : x ∈ Aw) (hBw_ne : Bw.Nonempty)
    (hrectw : ∀ x' y', ((treeProtocol T).prefix x' y' mMin hmMin, transcriptBefore (strat.noiseless e) tBob.val (x', y')) = (vm, π) ↔ x' ∈ Aw ∧ y' ∈ Bw) :
    (∑ k : Fin T, if mMin ≤ k.val ∧ k.val % 2 = 1 then
      distExpect (uniformOn Bw hBw_ne) (fun y => deltaBit (strat.noiseless e) k tBob.val (x, y))
    else 0) ≤ 1 := by
  let s := strat.noiseless e
  set Py := uniformOn Bw hBw_ne
  let Mt : TreeInput T 1 → Bool := fun y => strat.send x y tBob (strat.run x y e tBob.val tBob.isLt.le)
  let PathOf : TreeInput T 1 → (Fin T → Bool) := fun y => (treeProtocol T).transcript x y
  let π_ext : Bool → DeliveredBefore e (tBob.val + 1) → Bool := fun b d =>
    if hlt' : d.1.val.val < tBob.val then π ⟨d.1, hlt'⟩ else b
  have htr_ext : ∀ y ∈ Bw, transcriptBefore s (tBob.val + 1) (x, y) = π_ext (Mt y) := by
    intro y hyBw; funext d; dsimp only [π_ext]
    by_cases hlt' : d.1.val.val < tBob.val
    · rw [dif_pos hlt']
      exact congrFun (Prod.ext_iff.mp ((hrectw x y).mpr ⟨hxAw, hyBw⟩)).2 ⟨d.1, hlt'⟩
    · rw [dif_neg hlt']
      have hdeq : d.1.val = tBob := Fin.ext (by have := d.2; omega)
      have hsub : d.1 = ⟨tBob, ht⟩ := Subtype.ext hdeq
      simp only [transcriptBefore, s, hsub, Mt]
      exact (send_eq_noiseless_transcript strat e (x, y) tBob ht).symm
  have hchain_path : ∀ {γ : Type} [Fintype γ] (Z : TreeInput T 1 → γ),
      condEntropy (Py.map fun y => (PathOf y, Z y)) =
      ∑ k : Fin T, condEntropy (Py.map fun y =>
        (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, Z y))) := by
    intro γ _ Z
    suffices hind : ∀ (r : ℕ) (hr : r ≤ T),
        condEntropy (Py.map fun y => ((treeProtocol T).prefix x y r hr, Z y)) =
        ∑ k : Fin r, condEntropy (Py.map fun y =>
          (PathOf y ⟨k.val, lt_of_lt_of_le k.isLt hr⟩,
           ((treeProtocol T).prefix x y k.val (lt_of_lt_of_le k.isLt hr).le, Z y))) by
      have hT := hind T le_rfl
      have heq : (fun y : TreeInput T 1 => ((treeProtocol T).prefix x y T le_rfl, Z y)) =
          (fun y => (PathOf y, Z y)) := rfl
      rw [heq] at hT; exact hT
    intro r; induction r with
    | zero =>
      intro _; simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [condEntropy_eq_expect]; unfold distExpect; apply Finset.sum_eq_zero; intro z _
      by_cases hz : (Py.map fun y => ((treeProtocol T).prefix x y 0 (Nat.zero_le T), Z y)).snd.pmf z = 0
      · simp [hz]
      have hsh0 : shannonEntropy (condDist (Py.map fun y => ((treeProtocol T).prefix x y 0 (Nat.zero_le T), Z y)) z) = 0 := by
        unfold shannonEntropy
        have huniq : ∀ f : Fin 0 → Bool, f = Fin.elim0 := fun f => funext fun i => i.elim0
        rw [Finset.sum_eq_single Fin.elim0]
        · have h1 : (condDist (Py.map fun y => ((treeProtocol T).prefix x y 0 (Nat.zero_le T), Z y)) z).pmf Fin.elim0 = 1 := by
            have hsum := (condDist (Py.map fun y => ((treeProtocol T).prefix x y 0 (Nat.zero_le T), Z y)) z).sum_one
            rw [Finset.sum_eq_single Fin.elim0] at hsum; · exact hsum
            · intro f _ hne; exact absurd (huniq f) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          simp [negPLogP, log2, h1]
        · intro f _ hne; exact absurd (huniq f) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [hsh0]
    | succ r ih =>
      intro hr
      rw [Fin.sum_univ_castSucc]; simp only [Fin.coe_castSucc]; rw [← ih (Nat.le_of_succ_le hr)]
      let eqv : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
        { toFun := fun f => (f (Fin.last r), fun i => f i.castSucc)
          invFun := fun p i => if h : i.val < r then p.2 ⟨i.val, h⟩ else p.1
          left_inv := fun f => by
            funext i; by_cases h : i.val < r
            · simp [h]
            · have hi : i = Fin.last r := Fin.ext (by simp [Fin.last]; omega)
              simp [hi]
          right_inv := fun ⟨a, g⟩ => by
            apply Prod.ext; · simp [Fin.last]
            · funext i; simp [i.isLt] }
      have hsp := condEntropy_map_equiv_fst (Py.map fun y => ((treeProtocol T).prefix x y (r + 1) hr, Z y)) eqv
      rw [probDist_map_map] at hsp
      have hpair := condEntropy_pair (Py.map fun y =>
        (PathOf y ⟨r, hr⟩, ((treeProtocol T).prefix x y r (Nat.le_of_succ_le hr), Z y)))
      simp_rw [probDist_map_map] at hpair
      have hfn : ((fun p : (Fin (r + 1) → Bool) × γ => (eqv p.1, p.2)) ∘ fun y => ((treeProtocol T).prefix x y (r + 1) hr, Z y)) =
          (fun y => ((PathOf y ⟨r, hr⟩, (treeProtocol T).prefix x y r (Nat.le_of_succ_le hr)), Z y)) := by
        funext y; dsimp only [Function.comp_def, eqv, Equiv.coe_fn_mk]
        apply Prod.ext
        · apply Prod.ext
          · exact ((treeProtocol T).prefix_castLE x y hr le_rfl (Fin.last r)).symm
          · funext i; exact (treeProtocol T).prefix_castLE x y (Nat.le_succ r) hr i
        · rfl
      rw [hfn] at hsp; rw [← hsp]; exact hpair
  have hH_P0 : shannonEntropy (Py.map PathOf) =
      ∑ k : Fin T, condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, ()))) := by
    have hpr : (Py.map fun y => (PathOf y, ())) = (Py.map PathOf).prod (ProbDist.uniform : ProbDist Unit) := by
      apply probDist_eq_of_pmf'; intro ⟨a, ⟨⟩⟩
      simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_unit, Nat.cast_one, div_one, mul_one]
      apply Finset.sum_congr rfl; intro y _; simp
    rw [← condEntropy_prod (Py.map PathOf) (ProbDist.uniform : ProbDist Unit), ← hpr]
    exact hchain_path (fun _ => ())
  have hH_PM := hchain_path Mt
  have hmi_path : shannonEntropy (Py.map PathOf) - condEntropy (Py.map fun y => (PathOf y, Mt y)) =
      shannonEntropy (Py.map Mt) - condEntropy (Py.map fun y => (Mt y, PathOf y)) := by
    have hp1 := condEntropy_pair (Py.map fun y => (Mt y, (PathOf y, ())))
    have hp2 := condEntropy_pair (Py.map fun y => (PathOf y, (Mt y, ())))
    have hsw := condEntropy_map_equiv_fst (Py.map fun y => ((Mt y, PathOf y), ())) (Equiv.prodComm _ _)
    simp_rw [probDist_map_map] at hp1 hp2 hsw
    dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hsw
    have hunit : ∀ {α : Type} [Fintype α] (f : TreeInput T 1 → α),
        condEntropy (Py.map fun y => (f y, ())) = shannonEntropy (Py.map f) := by
      intro α _ f
      have hpr : (Py.map fun y => (f y, ())) = (Py.map f).prod (ProbDist.uniform : ProbDist Unit) := by
        apply probDist_eq_of_pmf'; intro ⟨a, ⟨⟩⟩
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_unit, Nat.cast_one, div_one, mul_one]
        apply Finset.sum_congr rfl; intro y _; simp
      rw [hpr, condEntropy_prod]
    have hd1 := condEntropy_map_equiv_snd (Py.map fun y => (Mt y, (PathOf y, ()))) (Equiv.prodPUnit _)
    have hd2 := condEntropy_map_equiv_snd (Py.map fun y => (PathOf y, (Mt y, ()))) (Equiv.prodPUnit _)
    rw [probDist_map_map] at hd1 hd2
    dsimp only [Function.comp_def] at hd1 hd2
    simp only [Equiv.prodPUnit_apply] at hd1 hd2
    rw [hunit PathOf] at hp1; rw [hunit Mt] at hp2; linarith
  have hMt_le : shannonEntropy (Py.map Mt) - condEntropy (Py.map fun y => (Mt y, PathOf y)) ≤ 1 := by
    have h1 : shannonEntropy (Py.map Mt) ≤ 1 := by
      unfold shannonEntropy; rw [Fintype.sum_bool]
      have hsum := (Py.map Mt).sum_one; rw [Fintype.sum_bool] at hsum
      have hle : (Py.map Mt).pmf true ≤ 1 := by linarith [(Py.map Mt).nonneg false]
      have hF : (Py.map Mt).pmf false = 1 - (Py.map Mt).pmf true := by linarith
      rw [hF]
      have hbe : negPLogP ((Py.map Mt).pmf true) + negPLogP (1 - (Py.map Mt).pmf true) =
          binaryEntropy ((Py.map Mt).pmf true) := rfl
      rw [hbe]
      exact binaryEntropy_le_one (ProbDist.nonneg _ _) hle
    have h2 := condEntropy_nonneg_bw (Py.map fun y => (Mt y, PathOf y))
    linarith
  have hterm_ge : ∀ k : Fin T,
      (if mMin ≤ k.val ∧ k.val % 2 = 1 then distExpect Py (fun y => deltaBit s k tBob.val (x, y)) else 0) ≤
      condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, ()))) -
      condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, Mt y))) := by
    intro k
    by_cases hk : mMin ≤ k.val ∧ k.val % 2 = 1
    · rw [if_pos hk]
      have h0_k : condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, ()))) =
          distExpect Py (fun y => bitCondEntropy s k tBob.val ((treeProtocol T).prefix x y k.val k.isLt.le) (transcriptBefore s tBob.val (x, y))) := by
        rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]; unfold distExpect
        apply Finset.sum_congr rfl; intro y _
        by_cases hyB : y ∈ Bw
        · apply congrArg (Py.pmf y * ·); dsimp only
          set vk := (treeProtocol T).prefix x y k.val k.isLt.le
          have htr_y : transcriptBefore s tBob.val (x, y) = π := (Prod.ext_iff.mp ((hrectw x y).mpr ⟨hxAw, hyB⟩)).2
          rw [htr_y]
          obtain ⟨Ak, Bk, hrectk⟩ := simultaneous_prefix_finset_rect_bw s k.isLt.le vk π
          have hxy_k : x ∈ Ak ∧ y ∈ Bk := (hrectk x y).mp (Prod.ext rfl htr_y)
          have hAk_ne : Ak.Nonempty := ⟨x, hxy_k.1⟩
          have hBk_ne : Bk.Nonempty := ⟨y, hxy_k.2⟩
          have hcdk := condDist_treeLaw_snd s k.val k.isLt.le tBob.val vk π Ak Bk hAk_ne hBk_ne hrectk
            (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩)
          have hBk_eq : ∀ y' : TreeInput T 1, y' ∈ Bk ↔ y' ∈ Bw ∧ (treeProtocol T).prefix x y' k.val k.isLt.le = vk := by
            intro y'; constructor
            · intro hyk
              have hvp := (hrectk x y').mpr ⟨hxy_k.1, hyk⟩
              have hvk' : (treeProtocol T).prefix x y' k.val k.isLt.le = vk := (Prod.ext_iff.mp hvp).1
              have htr' : transcriptBefore s tBob.val (x, y') = π := (Prod.ext_iff.mp hvp).2
              have hvm : (treeProtocol T).prefix x y' mMin hmMin = vm := by
                funext i
                have hc1 := (treeProtocol T).prefix_castLE x y' hk.1 k.isLt.le i
                have hc2 := (treeProtocol T).prefix_castLE x y hk.1 k.isLt.le i
                rw [← hc1, hvk']
                exact hc2.trans (congrFun (Prod.ext_iff.mp ((hrectw x y).mpr ⟨hxAw, hyB⟩)).1 i)
              exact ⟨((hrectw x y').mp (Prod.ext hvm htr')).2, hvk'⟩
            · rintro ⟨hyB', hvk'⟩
              exact ((hrectk x y').mp (Prod.ext hvk' (Prod.ext_iff.mp ((hrectw x y').mpr ⟨hxAw, hyB'⟩)).2)).2
          have hpos_k : 0 < (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ()))).snd.pmf (vk, ()) := by
            rw [probDist_map_snd]; simp only [ProbDist.map]
            have hPy_pos : 0 < Py.pmf y := by simp [Py, uniformOn, hyB]; exact hBw_ne
            have hle := Finset.single_le_sum
              (f := fun y' => if ((treeProtocol T).prefix x y' k.val k.isLt.le, ()) = (vk, ()) then Py.pmf y' else 0)
              (fun y' _ => by split_ifs; exact Py.nonneg _; exact le_rfl) (Finset.mem_univ y)
            rw [if_pos rfl] at hle; exact lt_of_lt_of_le hPy_pos (by convert hle)
          have hden_k : (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ()))).snd.pmf (vk, ()) =
              (Bk.card : ℝ) / (Bw.card : ℝ) := by
            rw [probDist_map_snd]; simp only [ProbDist.map]
            trans (∑ y' : TreeInput T 1, if y' ∈ Bk then (1 : ℝ) / (Bw.card : ℝ) else 0)
            · apply Finset.sum_congr rfl; intro y' _
              dsimp only [Py]; unfold uniformOn; dsimp only
              by_cases hyk : y' ∈ Bk
              · have ⟨hyB', hvk'⟩ := (hBk_eq y').mp hyk
                have hp : ((treeProtocol T).prefix x y' k.val k.isLt.le, ()) = (vk, ()) := Prod.ext hvk' rfl
                rw [if_pos hp, if_pos hyB', if_pos hyk]
              · rw [if_neg hyk]
                by_cases hp : ((treeProtocol T).prefix x y' k.val k.isLt.le, ()) = (vk, ())
                · have hyB' : y' ∉ Bw := fun h => hyk ((hBk_eq y').mpr ⟨h, congrArg Prod.fst hp⟩)
                  rw [if_pos hp, if_neg hyB']
                · rw [if_neg hp]
            · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
          have hcd_eq : condDist (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ()))) (vk, ()) =
              (uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩) := by
            apply probDist_eq_of_pmf'; intro c
            rw [condDist_pmf _ hpos_k, hden_k]
            have hnum : (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ()))).pmf (c, (vk, ())) =
                ((uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩)).pmf c *
                ((Bk.card : ℝ) / (Bw.card : ℝ)) := by
              simp only [ProbDist.map, Py, uniformOn, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro y' _
              have hBk_ne0 : (Bk.card : ℝ) ≠ 0 := by exact_mod_cast hBk_ne.card_pos.ne'
              have hB_ne0 : (Bw.card : ℝ) ≠ 0 := by exact_mod_cast hBw_ne.card_pos.ne'
              by_cases hyk : y' ∈ Bk
              · have ⟨hyB', hvk'⟩ := (hBk_eq y').mp hyk
                have hP_lbl : PathOf y' k = y'.labels ⟨⟨k, hk.2⟩, vk⟩ := by
                  dsimp only [PathOf]; rw [(treeProtocol T).transcript_step x y' k]
                  have heq : (fun j : Fin k.val => (treeProtocol T).transcript x y' (Fin.castLE k.isLt.le j)) = vk := by
                    funext j; exact ((treeProtocol T).prefix_castLE x y' k.isLt.le le_rfl j).trans (congrFun hvk' j)
                  rw [heq]; simp only [treeProtocol, hk.2, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte]; rfl
                by_cases hc : y'.labels ⟨⟨k, hk.2⟩, vk⟩ = c
                · have hp : (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ())) = (c, (vk, ())) :=
                    Prod.ext (hP_lbl.trans hc) (Prod.ext hvk' rfl)
                  rw [if_pos hp, if_pos hyB', if_pos hc, if_pos hyk]
                  field_simp [hBk_ne0, hB_ne0]
                · rw [if_neg (fun hh => hc (hP_lbl.symm.trans (congrArg Prod.fst hh))), if_neg hc, zero_mul]
              · rw [if_neg hyk, ite_self, zero_mul]
                by_cases hp : (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ())) = (c, (vk, ()))
                · have hyB' : y' ∉ Bw := fun h => hyk ((hBk_eq y').mpr ⟨h, congrArg (fun q : Bool × ((Fin k.val → Bool) × Unit) => q.2.1) hp⟩)
                  rw [if_pos hp, if_neg hyB']
                · rw [if_neg hp]
            have hdiv_pos : (0 : ℝ) < (Bk.card : ℝ) / (Bw.card : ℝ) :=
              div_pos (by exact_mod_cast hBk_ne.card_pos) (by exact_mod_cast hBw_ne.card_pos)
            rw [hnum, mul_div_cancel_right₀ _ hdiv_pos.ne']
          have hcd_tree : condDist ((treeLaw T).map fun xy' =>
              ((treeProtocol T).transcript xy'.1 xy'.2 k,
               ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s tBob.val xy'))) (vk, π) =
              (uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩) := by
            rw [← hcdk]
            have hpos_t : 0 < ((treeLaw T).map fun xy' =>
                ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s tBob.val xy')).pmf (vk, π) := by
              simp only [ProbDist.map]
              have htl_pos : 0 < (treeLaw T).pmf (x, y) := by
                simp only [treeLaw, ProbDist.prod, ProbDist.uniform]; positivity
              have hle := Finset.single_le_sum
                (f := fun xy' => if ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s tBob.val xy') = (vk, π)
                  then (treeLaw T).pmf xy' else 0)
                (fun xy' _ => by split_ifs; exact (treeLaw T).nonneg _; exact le_rfl) (Finset.mem_univ (x, y))
              have hcond : ((treeProtocol T).prefix (x, y).1 (x, y).2 k.val k.isLt.le, transcriptBefore s tBob.val (x, y)) = (vk, π) :=
                Prod.ext rfl htr_y
              rw [if_pos hcond] at hle; exact lt_of_lt_of_le htl_pos (by convert hle)
            apply probDist_eq_of_pmf'; intro c
            rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_t),
                condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_t), probDist_map_snd, probDist_map_snd]
            congr 1; simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xy' _
            by_cases hvp : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s tBob.val xy') = (vk, π)
            · have hvk' : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = vk := congrArg Prod.fst hvp
              have hlbl : (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩ := by
                rw [(treeProtocol T).transcript_step xy'.1 xy'.2 k]
                have heq : (fun j : Fin k.val => (treeProtocol T).transcript xy'.1 xy'.2 (Fin.castLE k.isLt.le j)) = vk := by
                  funext j; exact ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl j).trans (congrFun hvk' j)
                rw [heq]; simp only [treeProtocol, hk.2, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte]; rfl
              by_cases hc : xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩ = c
              · rw [if_pos (Prod.ext (hlbl.trans hc) hvp), if_pos (Prod.ext hc hvp)]
              · rw [if_neg (fun hh => hc (hlbl.symm.trans (congrArg Prod.fst hh))),
                    if_neg (fun hh => hc (congrArg Prod.fst hh))]
            · rw [if_neg (fun hh => hvp (congrArg Prod.snd hh)),
                  if_neg (fun hh => hvp (congrArg Prod.snd hh))]
          unfold bitCondEntropy; rw [hcd_eq, ← hcd_tree]
        · have h0 : Py.pmf y = 0 := by simp [Py, uniformOn, hyB]
          simp [h0]
      have h1_k : condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, Mt y))) =
          distExpect Py (fun y => bitCondEntropy s k (tBob.val + 1) ((treeProtocol T).prefix x y k.val k.isLt.le) (transcriptBefore s (tBob.val + 1) (x, y))) := by
        rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]; unfold distExpect
        apply Finset.sum_congr rfl; intro y _
        by_cases hyB : y ∈ Bw
        · apply congrArg (Py.pmf y * ·); dsimp only
          set vk := (treeProtocol T).prefix x y k.val k.isLt.le
          have hπ1 := htr_ext y hyB; rw [hπ1]
          obtain ⟨Ak, Bk, hrectk⟩ := simultaneous_prefix_finset_rect_bw s k.isLt.le vk (π_ext (Mt y))
          have hxy_k : x ∈ Ak ∧ y ∈ Bk := (hrectk x y).mp (Prod.ext rfl hπ1)
          have hAk_ne : Ak.Nonempty := ⟨x, hxy_k.1⟩
          have hBk_ne : Bk.Nonempty := ⟨y, hxy_k.2⟩
          have hcdk := condDist_treeLaw_snd s k.val k.isLt.le (tBob.val + 1) vk (π_ext (Mt y)) Ak Bk hAk_ne hBk_ne hrectk
            (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩)
          have hBk_eq : ∀ y' : TreeInput T 1, y' ∈ Bk ↔ y' ∈ Bw ∧ (treeProtocol T).prefix x y' k.val k.isLt.le = vk ∧ Mt y' = Mt y := by
            intro y'; constructor
            · intro hyk
              have hvp := (hrectk x y').mpr ⟨hxy_k.1, hyk⟩
              have hvk' : (treeProtocol T).prefix x y' k.val k.isLt.le = vk := (Prod.ext_iff.mp hvp).1
              have htr1 : transcriptBefore s (tBob.val + 1) (x, y') = π_ext (Mt y) := (Prod.ext_iff.mp hvp).2
              have htr0 : transcriptBefore s tBob.val (x, y') = π := by
                funext d; have h := congrFun htr1 ⟨d.1, Nat.lt_succ_of_lt d.2⟩
                dsimp only [π_ext] at h; rw [dif_pos d.2] at h; exact h
              have hvm : (treeProtocol T).prefix x y' mMin hmMin = vm := by
                funext i
                have hc1 := (treeProtocol T).prefix_castLE x y' hk.1 k.isLt.le i
                have hc2 := (treeProtocol T).prefix_castLE x y hk.1 k.isLt.le i
                rw [← hc1, hvk']
                exact hc2.trans (congrFun (Prod.ext_iff.mp ((hrectw x y).mpr ⟨hxAw, hyB⟩)).1 i)
              have hMy : Mt y' = Mt y := by
                have h := congrFun htr1 ⟨⟨tBob, ht⟩, Nat.lt_succ_self tBob.val⟩
                dsimp only [π_ext, transcriptBefore] at h
                rw [dif_neg (lt_irrefl _)] at h
                exact (send_eq_noiseless_transcript strat e (x, y') tBob ht).trans h
              exact ⟨((hrectw x y').mp (Prod.ext hvm htr0)).2, hvk', hMy⟩
            · rintro ⟨hyB', hvk', hMy⟩
              exact ((hrectk x y').mp (Prod.ext hvk' (by rw [htr_ext y' hyB', hMy]))).2
          have hpos_k : 0 < (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y'))).snd.pmf (vk, Mt y) := by
            rw [probDist_map_snd]; simp only [ProbDist.map]
            have hPy_pos : 0 < Py.pmf y := by simp [Py, uniformOn, hyB]; exact hBw_ne
            have hle := Finset.single_le_sum
              (f := fun y' => if ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y') = (vk, Mt y) then Py.pmf y' else 0)
              (fun y' _ => by split_ifs; exact Py.nonneg _; exact le_rfl) (Finset.mem_univ y)
            rw [if_pos rfl] at hle; exact lt_of_lt_of_le hPy_pos (by convert hle)
          have hden_k : (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y'))).snd.pmf (vk, Mt y) =
              (Bk.card : ℝ) / (Bw.card : ℝ) := by
            rw [probDist_map_snd]; simp only [ProbDist.map]
            trans (∑ y' : TreeInput T 1, if y' ∈ Bk then (1 : ℝ) / (Bw.card : ℝ) else 0)
            · apply Finset.sum_congr rfl; intro y' _
              dsimp only [Py]; unfold uniformOn; dsimp only
              by_cases hyk : y' ∈ Bk
              · have ⟨hyB', hvk', hMy⟩ := (hBk_eq y').mp hyk
                rw [if_pos (Prod.ext hvk' hMy), if_pos hyB', if_pos hyk]
              · rw [if_neg hyk]
                by_cases hp : ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y') = (vk, Mt y)
                · have hyB' : y' ∉ Bw := fun h => hyk ((hBk_eq y').mpr ⟨h, congrArg Prod.fst hp, congrArg Prod.snd hp⟩)
                  rw [if_pos hp, if_neg hyB']
                · rw [if_neg hp]
            · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
          have hcd_eq : condDist (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y'))) (vk, Mt y) =
              (uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩) := by
            apply probDist_eq_of_pmf'; intro c
            rw [condDist_pmf _ hpos_k, hden_k]
            have hnum : (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y'))).pmf (c, (vk, Mt y)) =
                ((uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩)).pmf c *
                ((Bk.card : ℝ) / (Bw.card : ℝ)) := by
              simp only [ProbDist.map, Py, uniformOn, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro y' _
              have hBk_ne0 : (Bk.card : ℝ) ≠ 0 := by exact_mod_cast hBk_ne.card_pos.ne'
              have hB_ne0 : (Bw.card : ℝ) ≠ 0 := by exact_mod_cast hBw_ne.card_pos.ne'
              by_cases hyk : y' ∈ Bk
              · have ⟨hyB', hvk', hMy⟩ := (hBk_eq y').mp hyk
                have hP_lbl : PathOf y' k = y'.labels ⟨⟨k, hk.2⟩, vk⟩ := by
                  dsimp only [PathOf]; rw [(treeProtocol T).transcript_step x y' k]
                  have heq : (fun j : Fin k.val => (treeProtocol T).transcript x y' (Fin.castLE k.isLt.le j)) = vk := by
                    funext j; exact ((treeProtocol T).prefix_castLE x y' k.isLt.le le_rfl j).trans (congrFun hvk' j)
                  rw [heq]; simp only [treeProtocol, hk.2, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte]; rfl
                by_cases hc : y'.labels ⟨⟨k, hk.2⟩, vk⟩ = c
                · rw [if_pos (Prod.ext (hP_lbl.trans hc) (Prod.ext hvk' hMy)), if_pos hyB', if_pos hc, if_pos hyk]
                  field_simp [hBk_ne0, hB_ne0]
                · rw [if_neg (fun hh => hc (hP_lbl.symm.trans (congrArg Prod.fst hh))), if_neg hc, zero_mul]
              · rw [if_neg hyk, ite_self, zero_mul]
                by_cases hp : (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y')) = (c, (vk, Mt y))
                · have hyB' : y' ∉ Bw := fun h => hyk ((hBk_eq y').mpr ⟨h, congrArg (fun q : Bool × ((Fin k.val → Bool) × Bool) => q.2.1) hp,
                    congrArg (fun q : Bool × ((Fin k.val → Bool) × Bool) => q.2.2) hp⟩)
                  rw [if_pos hp, if_neg hyB']
                · rw [if_neg hp]
            have hdiv_pos : (0 : ℝ) < (Bk.card : ℝ) / (Bw.card : ℝ) :=
              div_pos (by exact_mod_cast hBk_ne.card_pos) (by exact_mod_cast hBw_ne.card_pos)
            rw [hnum, mul_div_cancel_right₀ _ hdiv_pos.ne']
          have hcd_tree : condDist ((treeLaw T).map fun xy' =>
              ((treeProtocol T).transcript xy'.1 xy'.2 k,
               ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (tBob.val + 1) xy'))) (vk, π_ext (Mt y)) =
              (uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩) := by
            rw [← hcdk]
            have hpos_t : 0 < ((treeLaw T).map fun xy' =>
                ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (tBob.val + 1) xy')).pmf (vk, π_ext (Mt y)) := by
              simp only [ProbDist.map]
              have htl_pos : 0 < (treeLaw T).pmf (x, y) := by
                simp only [treeLaw, ProbDist.prod, ProbDist.uniform]; positivity
              have hle := Finset.single_le_sum
                (f := fun xy' => if ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (tBob.val + 1) xy') = (vk, π_ext (Mt y))
                  then (treeLaw T).pmf xy' else 0)
                (fun xy' _ => by split_ifs; exact (treeLaw T).nonneg _; exact le_rfl) (Finset.mem_univ (x, y))
              have hcond : ((treeProtocol T).prefix (x, y).1 (x, y).2 k.val k.isLt.le, transcriptBefore s (tBob.val + 1) (x, y)) = (vk, π_ext (Mt y)) :=
                Prod.ext rfl hπ1
              rw [if_pos hcond] at hle; exact lt_of_lt_of_le htl_pos (by convert hle)
            apply probDist_eq_of_pmf'; intro c
            rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_t),
                condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_t), probDist_map_snd, probDist_map_snd]
            congr 1; simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xy' _
            by_cases hvp : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (tBob.val + 1) xy') = (vk, π_ext (Mt y))
            · have hvk' : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = vk := congrArg Prod.fst hvp
              have hlbl : (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩ := by
                rw [(treeProtocol T).transcript_step xy'.1 xy'.2 k]
                have heq : (fun j : Fin k.val => (treeProtocol T).transcript xy'.1 xy'.2 (Fin.castLE k.isLt.le j)) = vk := by
                  funext j; exact ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl j).trans (congrFun hvk' j)
                rw [heq]; simp only [treeProtocol, hk.2, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte]; rfl
              by_cases hc : xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩ = c
              · rw [if_pos (Prod.ext (hlbl.trans hc) hvp), if_pos (Prod.ext hc hvp)]
              · rw [if_neg (fun hh => hc (hlbl.symm.trans (congrArg Prod.fst hh))),
                    if_neg (fun hh => hc (congrArg Prod.fst hh))]
            · rw [if_neg (fun hh => hvp (congrArg Prod.snd hh)),
                  if_neg (fun hh => hvp (congrArg Prod.snd hh))]
          unfold bitCondEntropy; rw [hcd_eq, ← hcd_tree]
        · have h0 : Py.pmf y = 0 := by simp [Py, uniformOn, hyB]
          simp [h0]
      rw [h0_k, h1_k, ← distExpect_sub]; rfl
    · rw [if_neg hk]
      have hdp := condEntropy_map_snd_le (Py.map fun y =>
        (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, Mt y))) (fun q => (q.1, ()))
      rw [probDist_map_map] at hdp; dsimp only [Function.comp_def] at hdp; linarith
  have hsum_k := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm_ge k
  rw [Finset.sum_sub_distrib] at hsum_k
  linarith [hsum_k, hH_P0, hH_PM, hmi_path, hMt_le]

/-- Key pointwise-in-expectation inequality for Theorem 3 Step 1:
for any fixed mask `e`, `tStar ≤ tBob`, with `e tBob = false`,
`E[min(S_{< m₀}, 1)] - (1 - E[bobNewEntropyDrop]) ≤ E[min(S_{< m₀}, 1) · bobNewEntropyDrop]`. -/
theorem min_aliceMinoritySumBefore_mul_bobNewEntropyDrop_ge {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar tBob : Fin N) (hlt : tStar.val ≤ tBob.val)
    (ht : e tBob = false) :
    distExpect (treeLaw T) (fun xy => min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1) -
      (1 - distExpect (treeLaw T) (fun xy => bobNewEntropyDrop strat e tStar tBob.val xy)) ≤
    distExpect (treeLaw T) (fun xy =>
      min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
      bobNewEntropyDrop strat e tStar tBob.val xy) := by
  let s := strat.noiseless e
  let W := bobWasteCondKey strat e tStar tBob.val
  rw [treeLaw_total_expect W, treeLaw_total_expect W, treeLaw_total_expect W]
  have hsum1 : (1 : ℝ) = ∑ w, ((treeLaw T).map W).pmf w * 1 := by
    simp only [mul_one]; exact ((treeLaw T).map W).sum_one.symm
  rw [hsum1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro w _
  by_cases hpos : 0 < ((treeLaw T).map W).pmf w
  · rw [← mul_sub, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
    set Pw := condDist ((treeLaw T).map fun xy => (xy, W xy)) w
    obtain ⟨xy0, hxy0⟩ : ∃ xy0, W xy0 = w := by
      by_contra hno; push_neg at hno
      have h0 : ((treeLaw T).map W).pmf w = 0 := by
        simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy _; simp [hno xy]
      linarith
    set x := w.1
    set m0 := w.2.1.val
    set vpad := w.2.2.1
    set π := w.2.2.2
    set u0 := min (aliceMinoritySumBefore strat e tStar tBob.val xy0) 1
    have hu0_hi : u0 ≤ 1 := min_le_right _ _
    have hU_const : ∀ xy, W xy = w → min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 = u0 := by
      intro xy hWxy
      have heqW : W xy = W xy0 := hWxy.trans hxy0.symm
      have hm0_eq : cutIdx strat e tStar xy = cutIdx strat e tStar xy0 :=
        congrArg (fun q => q.2.1.val) heqW
      have htr_eq : transcriptBefore s tBob.val xy = transcriptBefore s tBob.val xy0 :=
        congrArg (fun q => q.2.2.2) heqW
      have hpad_eq : (fun i : Fin T => if i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false) =
          (fun i : Fin T => if i.val < cutIdx strat e tStar xy0 then (treeProtocol T).transcript xy0.1 xy0.2 i else false) :=
        congrArg (fun q => q.2.2.1) heqW
      apply congrArg (fun z => min z 1); unfold aliceMinoritySumBefore
      apply Finset.sum_congr rfl; intro m _
      rw [hm0_eq]
      by_cases hm : m.1.val < cutIdx strat e tStar xy0
      · rw [if_pos hm, if_pos hm]
        have hpref_m : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le =
            (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le := by
          funext i
          have hi : i.val < cutIdx strat e tStar xy0 := lt_trans i.isLt hm
          have hp := congrFun hpad_eq ⟨i.val, lt_trans i.isLt m.1.isLt⟩
          rw [hm0_eq, if_pos hi, if_pos hi] at hp
          rw [← (treeProtocol T).prefix_castLE xy.1 xy.2 m.1.isLt.le le_rfl i,
              ← (treeProtocol T).prefix_castLE xy0.1 xy0.2 m.1.isLt.le le_rfl i]
          exact hp
        unfold bitMinProb; rw [hpref_m, htr_eq]
      · rw [if_neg hm, if_neg hm]
    have hEU : distExpect Pw (fun xy => min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1) = u0 := by
      rw [← distExpect_const Pw u0]; unfold distExpect; apply Finset.sum_congr rfl; intro xy _
      by_cases h0 : Pw.pmf xy = 0
      · simp [h0]
      · apply congrArg (Pw.pmf xy * ·); exact hU_const xy (condDist_treeLaw_support W w hpos xy h0)
    have hEUV : distExpect Pw (fun xy => min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
          bobNewEntropyDrop strat e tStar tBob.val xy) =
        u0 * distExpect Pw (fun xy => bobNewEntropyDrop strat e tStar tBob.val xy) := by
      rw [← distExpect_const_mul]; unfold distExpect; apply Finset.sum_congr rfl; intro xy _
      by_cases h0 : Pw.pmf xy = 0
      · simp [h0]
      · apply congrArg (Pw.pmf xy * ·); dsimp only
        rw [hU_const xy (condDist_treeLaw_support W w hpos xy h0)]
    set vbar := distExpect Pw (fun xy => bobNewEntropyDrop strat e tStar tBob.val xy)
    have hvbar_le_one : vbar ≤ 1 := by
      set mMin := min m0 T
      have hmMin_le : mMin ≤ T := min_le_right _ _
      let vm : Fin mMin → Bool := fun i => vpad ⟨i.val, lt_of_lt_of_le i.isLt hmMin_le⟩
      obtain ⟨Aw, Bw, hrectw⟩ := simultaneous_prefix_finset_rect_bw s hmMin_le vm π
      have hm0_xy0 : m0 = cutIdx strat e tStar xy0 := congrArg (fun q => q.2.1.val) hxy0.symm
      have hxy0_pref : (treeProtocol T).prefix xy0.1 xy0.2 mMin hmMin_le = vm := by
        funext i; dsimp only [vm]
        have him : i.val < cutIdx strat e tStar xy0 := by
          have := lt_of_lt_of_le i.isLt (min_le_left m0 T); omega
        have hp := congrFun (congrArg (fun q => q.2.2.1) hxy0) ⟨i.val, lt_of_lt_of_le i.isLt hmMin_le⟩
        dsimp only [W, bobWasteCondKey] at hp; rw [if_pos him] at hp
        rw [← (treeProtocol T).prefix_castLE xy0.1 xy0.2 hmMin_le le_rfl i]; exact hp
      have hxy0_tr : transcriptBefore s tBob.val xy0 = π := congrArg (fun q => q.2.2.2) hxy0
      have hxy0_x : xy0.1 = x := congrArg Prod.fst hxy0
      have hxy0_in : x ∈ Aw ∧ xy0.2 ∈ Bw := (hrectw x xy0.2).mp (Prod.ext (hxy0_x ▸ hxy0_pref) (hxy0_x ▸ hxy0_tr))
      have hBw_ne : Bw.Nonempty := ⟨xy0.2, hxy0_in.2⟩
      have hW_iff : ∀ xy : TreeInput T 0 × TreeInput T 1, W xy = w ↔ xy.1 = x ∧ xy.2 ∈ Bw := by
        intro xy; constructor
        · intro hWxy
          have hx_eq : xy.1 = x := congrArg Prod.fst hWxy
          have htr_eq : transcriptBefore s tBob.val xy = π := congrArg (fun q => q.2.2.2) hWxy
          have hpref_eq : (treeProtocol T).prefix xy.1 xy.2 mMin hmMin_le = vm := by
            funext i; dsimp only [vm]
            have him : i.val < cutIdx strat e tStar xy := by
              have : m0 = cutIdx strat e tStar xy := congrArg (fun q => q.2.1.val) hWxy.symm
              have := lt_of_lt_of_le i.isLt (min_le_left m0 T); omega
            have hp := congrFun (congrArg (fun q => q.2.2.1) hWxy) ⟨i.val, lt_of_lt_of_le i.isLt hmMin_le⟩
            dsimp only [W, bobWasteCondKey] at hp; rw [if_pos him] at hp
            rw [← (treeProtocol T).prefix_castLE xy.1 xy.2 hmMin_le le_rfl i]; exact hp
          exact ⟨hx_eq, ((hrectw x xy.2).mp (Prod.ext (hx_eq ▸ hpref_eq) (hx_eq ▸ htr_eq))).2⟩
        · rintro ⟨hx_eq, hyBw⟩
          have hvp := (hrectw x xy.2).mpr ⟨hxy0_in.1, hyBw⟩
          have hxy_eq : xy = (x, xy.2) := Prod.ext hx_eq rfl
          have hpref_eq : (treeProtocol T).prefix xy.1 xy.2 mMin hmMin_le = vm := by
            rw [hx_eq]; exact (Prod.ext_iff.mp hvp).1
          have htr_eq : transcriptBefore s tBob.val xy = π := by
            rw [hxy_eq]; exact (Prod.ext_iff.mp hvp).2
          have hpref_cut : (treeProtocol T).prefix xy0.1 xy0.2 (min (cutIdx strat e tStar xy0) T) (min_le_right _ _) =
              (treeProtocol T).prefix xy.1 xy.2 (min (cutIdx strat e tStar xy0) T) (min_le_right _ _) := by
            funext i
            have hi : i.val < mMin := by have := i.isLt; omega
            have h1 := congrFun hxy0_pref ⟨i.val, hi⟩
            have h2 := congrFun hpref_eq ⟨i.val, hi⟩
            have hc1 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 (min_le_right _ _) le_rfl i
            have hc2 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 hmMin_le le_rfl ⟨i.val, hi⟩
            have hc3 := (treeProtocol T).prefix_castLE xy.1 xy.2 (min_le_right _ _) le_rfl i
            have hc4 := (treeProtocol T).prefix_castLE xy.1 xy.2 hmMin_le le_rfl ⟨i.val, hi⟩
            exact hc1.symm.trans (hc2.trans (h1.trans (h2.symm.trans (hc4.symm.trans hc3))))
          have hcut_eq : cutIdx strat e tStar xy0 = cutIdx strat e tStar xy :=
            cutIdx_eq_of_prefix_and_transcript strat e tStar tBob.val hlt xy0 xy hpref_cut (hxy0_tr.trans htr_eq.symm)
          rw [← hxy0]
          apply Prod.ext
          · exact hx_eq.trans hxy0_x.symm
          · apply Prod.ext
            · exact Fin.ext hcut_eq.symm
            · apply Prod.ext
              · dsimp only [W, bobWasteCondKey]; funext i; rw [← hcut_eq]
                by_cases hi : i.val < cutIdx strat e tStar xy0
                · rw [if_pos hi, if_pos hi]
                  have hiMin : i.val < mMin := lt_min (by omega) i.isLt
                  have h1 := congrFun hpref_eq ⟨i.val, hiMin⟩
                  have h2 := congrFun hxy0_pref ⟨i.val, hiMin⟩
                  have hc1 := (treeProtocol T).prefix_castLE xy.1 xy.2 hmMin_le le_rfl ⟨i.val, hiMin⟩
                  have hc2 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 hmMin_le le_rfl ⟨i.val, hiMin⟩
                  exact hc1.trans (h1.trans (h2.symm.trans hc2.symm))
                · rw [if_neg hi, if_neg hi]
              · exact htr_eq.trans hxy0_tr.symm
      set Py := uniformOn Bw hBw_ne
      have hPw_eq : Pw = Py.map (fun y => (x, y)) := by
        apply probDist_eq_of_pmf'; intro xy
        rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd]
        have hden : ((treeLaw T).map W).pmf w = (Bw.card : ℝ) / (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) := by
          simp only [ProbDist.map, treeLaw, ProbDist.prod, ProbDist.uniform]
          rw [Fintype.sum_prod_type]
          trans (∑ x' : TreeInput T 0, if x' = x then ∑ y' : TreeInput T 1, if y' ∈ Bw then
              (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0 else 0)
          · apply Finset.sum_congr rfl; intro x' _
            by_cases hx' : x' = x
            · rw [if_pos hx']; apply Finset.sum_congr rfl; intro y' _
              by_cases hy' : y' ∈ Bw
              · rw [if_pos ((hW_iff (x', y')).mpr ⟨hx', hy'⟩), if_pos hy']
              · rw [if_neg (fun h => hy' ((hW_iff (x', y')).mp h).2), if_neg hy']
            · rw [if_neg hx']; apply Finset.sum_eq_zero; intro y' _
              rw [if_neg (fun h => hx' ((hW_iff (x', y')).mp h).1)]
          · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]; ring
        rw [hden]
        have hC_pos : (0 : ℝ) < (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) := by positivity
        have hB_pos : (0 : ℝ) < (Bw.card : ℝ) := by exact_mod_cast hBw_ne.card_pos
        by_cases hWxy : W xy = w
        · have ⟨hx_eq, hyBw⟩ := (hW_iff xy).mp hWxy
          have hnum : ((treeLaw T).map fun xy' => (xy', W xy')).pmf (xy, w) =
              1 / (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) := by
            simp only [ProbDist.map, treeLaw, ProbDist.prod, ProbDist.uniform]
            trans (∑ xy', if xy' = xy then (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0)
            · apply Finset.sum_congr rfl; intro xy' _
              by_cases h1 : xy' = xy
              · subst h1; have hp : (xy', W xy') = (xy', w) := Prod.ext rfl hWxy
                rw [if_pos hp, if_pos rfl]
              · rw [if_neg (fun h => h1 (congrArg Prod.fst h)), if_neg h1]
            · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]; ring
          have hrhs : (Py.map (fun y => (x, y))).pmf xy = 1 / (Bw.card : ℝ) := by
            simp only [ProbDist.map, Py, uniformOn]
            trans (∑ y', if y' = xy.2 then 1 / (Bw.card : ℝ) else 0)
            · apply Finset.sum_congr rfl; intro y' _
              by_cases h1 : y' = xy.2
              · subst h1; have hp : (x, xy.2) = xy := Prod.ext hx_eq.symm rfl
                rw [if_pos hp, if_pos hyBw, if_pos rfl]
              · rw [if_neg (fun h => h1 (congrArg Prod.snd h)), if_neg h1]
            · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
          rw [hnum, hrhs]
          have hC0 : (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) ≠ 0 := hC_pos.ne'
          have hB0 : (Bw.card : ℝ) ≠ 0 := hB_pos.ne'
          rw [div_div_div_cancel_right₀ hC0]
        · have hnum : ((treeLaw T).map fun xy' => (xy', W xy')).pmf (xy, w) = 0 := by
            simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy' _
            split_ifs with h
            · exfalso; have h1 : xy' = xy := congrArg Prod.fst h; subst h1; exact hWxy (congrArg Prod.snd h)
            · rfl
          have hrhs : (Py.map (fun y => (x, y))).pmf xy = 0 := by
            simp only [ProbDist.map, Py, uniformOn]; apply Finset.sum_eq_zero; intro y' _
            split_ifs with h1 h2
            · exfalso; exact hWxy ((hW_iff xy).mpr ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1) ▸ h2⟩)
            · rfl
            · rfl
          rw [hnum, zero_div, hrhs]
      have hvbar_eq : vbar = ∑ k : Fin T,
          if m0 ≤ k.val ∧ k.val % 2 = 1 then distExpect Py (fun y => deltaBit s k tBob.val (x, y)) else 0 := by
        dsimp only [vbar]; rw [hPw_eq, distExpect_map]; unfold bobNewEntropyDrop
        rw [distExpect_finset_sum]; apply Finset.sum_congr rfl; intro k _
        by_cases hk : m0 ≤ k.val ∧ k.val % 2 = 1
        · rw [if_pos hk]; unfold distExpect; apply Finset.sum_congr rfl; intro y _
          by_cases hyB : y ∈ Bw
          · have hm0_y : cutIdx strat e tStar (x, y) = m0 :=
              congrArg (fun q => q.2.1.val) ((hW_iff (x, y)).mpr ⟨rfl, hyB⟩)
            dsimp only; rw [hm0_y, if_pos hk]
          · have h0 : Py.pmf y = 0 := by simp [Py, uniformOn, hyB]
            simp [h0]
        · rw [if_neg hk]; unfold distExpect; apply Finset.sum_eq_zero; intro y _
          by_cases hyB : y ∈ Bw
          · have hm0_y : cutIdx strat e tStar (x, y) = m0 :=
              congrArg (fun q => q.2.1.val) ((hW_iff (x, y)).mpr ⟨rfl, hyB⟩)
            dsimp only; rw [hm0_y, if_neg hk, mul_zero]
          · have h0 : Py.pmf y = 0 := by simp [Py, uniformOn, hyB]
            simp [h0]
      rw [hvbar_eq]
      by_cases hm0_le : m0 ≤ T
      · have hmMin_eq : mMin = m0 := min_eq_left hm0_le
        have hch := path_chain_rule_sum_delta_le_one strat e tBob ht mMin hmMin_le vm π Aw Bw x hxy0_in.1 hBw_ne hrectw
        refine le_trans (le_of_eq ?_) hch
        apply Finset.sum_congr rfl; intro k _; rw [hmMin_eq]
      · have hzero : (∑ k : Fin T, if m0 ≤ k.val ∧ k.val % 2 = 1 then
            distExpect Py (fun y => deltaBit s k tBob.val (x, y)) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          rw [if_neg (fun h => by have := k.isLt; omega)]
        rw [hzero]; exact zero_le_one
    rw [← hsum1, hEU, hEUV]
    have hdiff : u0 * vbar - (u0 - (1 - vbar)) = (1 - u0) * (1 - vbar) := by ring
    nlinarith [hu0_hi, hvbar_le_one, hdiff]
  · have h0 : ((treeLaw T).map W).pmf w = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
    simp [h0]

/-- **Good-block Bob off-path waste lower bound (`main.tex` eq. (509)).**
Averaging `bob_waste_single_slot_lower` over `maskExpect ε`, restricting to pairwise disjoint
`r ∈ goodBlocksSafe` and World-1 single-erasure events `S_r^{(1)}(t*)` (`t* ∈ firstHalfAlice r`),
and applying `min_aliceMinoritySumBefore_mul_bobNewEntropyDrop_ge` on each `tBob ∈ secondHalfBob r`. -/
theorem bob_waste_good_blocks_lower {T N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hL : 2 ≤ L) (hK : off + 2 * L * K ≤ N) :
    ε * (1 - ε) ^ (2 * L - 1) *
      ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
        ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            (maskExpect ε hε hε' (fun e =>
              distExpect (treeLaw T) (fun xy =>
                min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1)) -
            (1 - maskExpect ε hε hε' (fun e =>
              distExpect (treeLaw T) (fun xy =>
                bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy)))) ≤
    maskExpect ε hε hε' (fun e => offPathWasteB (strat.noiseless e)) := by
  have hL1 : 1 ≤ L := by omega
  have h1 : ε * (1 - ε) ^ (2 * L - 1) *
      ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
        ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            (maskExpect ε hε hε' (fun e =>
              distExpect (treeLaw T) (fun xy =>
                min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1)) -
            (1 - maskExpect ε hε hε' (fun e =>
              distExpect (treeLaw T) (fun xy =>
                bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy)))) ≤
      maskExpect ε hε hε' (fun e =>
        ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
          ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
            if e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false then
              ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
                distExpect (treeLaw T) (fun xy =>
                  min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
                  bobNewEntropyDrop strat e tStar tBob.val xy)
            else 0) := by
    rw [Finset.mul_sum, show maskExpect ε hε hε' (fun e =>
        ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
          ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
            if e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false then
              ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
                distExpect (treeLaw T) (fun xy =>
                  min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
                  bobNewEntropyDrop strat e tStar tBob.val xy)
            else 0) =
        ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
          maskExpect ε hε hε' (fun e =>
            ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
              if e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false then
                ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
                  distExpect (treeLaw T) (fun xy =>
                    min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
                    bobNewEntropyDrop strat e tStar tBob.val xy)
              else 0) by unfold maskExpect; exact distExpect_finset_sum _ _ _]
    apply Finset.sum_le_sum; intro r _
    have hr_lt : blockStart off L r.val + 2 * L ≤ N := by
      have hrl := r.isLt
      have : blockStart off L r.val + 2 * L = off + 2 * L * (r.val + 1) := by unfold blockStart; ring
      rw [this]; exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * L) (Nat.succ_le_of_lt hrl)) off) hK
    rw [Finset.mul_sum, show maskExpect ε hε hε' (fun e =>
        ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          if e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false then
            ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
              distExpect (treeLaw T) (fun xy =>
                min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
                bobNewEntropyDrop strat e tStar tBob.val xy)
          else 0) =
        ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          maskExpect ε hε hε' (fun e =>
            if e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false then
              ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
                distExpect (treeLaw T) (fun xy =>
                  min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
                  bobNewEntropyDrop strat e tStar tBob.val xy)
            else 0) by unfold maskExpect; exact distExpect_finset_sum _ _ _]
    apply Finset.sum_le_sum; intro tStar htStar
    have htStar_in : inBlock off L r.val tStar := by
      unfold firstHalfAlice at htStar
      have hm := (Finset.mem_filter.mp htStar).2.1
      unfold inFirstHalf at hm; unfold inBlock; omega
    have hpull : ε * (1 - ε) ^ (2 * L - 1) *
        ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
          (maskExpect ε hε hε' (fun e =>
            distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1)) -
          (1 - maskExpect ε hε hε' (fun e =>
            distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy)))) =
        ε * (1 - ε) ^ (2 * L - 1) * maskExpect ε hε hε' (fun e =>
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            (distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1) -
            (1 - distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy)))) := by
      congr 1; symm
      exact (distExpect_finset_sum (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N) _ _).trans
        (Finset.sum_congr rfl fun tBob _ => by
          change distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N) _ = _
          rw [distExpect_sub, distExpect_sub, distExpect_const]; rfl)
    rw [hpull, maskW1_expect_eq_ind hε hε' off L r.val hL1 hr_lt tStar htStar_in
      (fun e => ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
        (distExpect (treeLaw T) (fun xy => min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1) -
        (1 - distExpect (treeLaw T) (fun xy => bobNewEntropyDrop strat e tStar tBob.val xy))))]
    unfold maskExpect; apply distExpect_mono; intro e
    by_cases hev : e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false
    · rw [if_pos hev, if_pos hev]
      apply Finset.sum_le_sum; intro tBob htBob
      unfold secondHalfBob at htBob; unfold firstHalfAlice at htStar
      have hBob_mem := (Finset.mem_filter.mp htBob).2
      have htStar_lt_Bob : tStar.val ≤ tBob.val := by
        have h1 := (Finset.mem_filter.mp htStar).2.1
        have h2 := hBob_mem.1; unfold inFirstHalf at h1; unfold inSecondHalf at h2; omega
      have hBob_in : inBlock off L r.val tBob := by
        have h2 := hBob_mem.1; unfold inSecondHalf at h2; unfold inBlock; omega
      have hBob_ne : tBob ≠ tStar := by
        intro heq; have h1 := (Finset.mem_filter.mp htStar).2.1
        have h2 := hBob_mem.1; subst heq; unfold inFirstHalf at h1; unfold inSecondHalf at h2; omega
      have heBob : e tBob = false := hev.2 tBob hBob_in hBob_ne
      exact min_aliceMinoritySumBefore_mul_bobNewEntropyDrop_ge strat e tStar tBob htStar_lt_Bob heBob
    · rw [if_neg hev, if_neg hev]
  refine le_trans h1 (distExpect_mono _ fun e => ?_)
  refine le_trans ?_ (bob_waste_single_slot_lower (strat.noiseless e))
  have hslot_le : ∀ (tStar tBob : Fin N), tStar.val ≤ tBob.val →
      distExpect (treeLaw T) (fun xy =>
        min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
        bobNewEntropyDrop strat e tStar tBob.val xy) ≤
      ∑ k : Fin T, if k.val % 2 = 1 then
        distExpect (treeLaw T) (fun xy =>
          (∑ m : Fin T, if m.val < k.val ∧ m.val % 2 = 0 then
            bitMinProb (strat.noiseless e) m tBob.val xy else 0) *
          deltaBit (strat.noiseless e) k tBob.val xy)
      else 0 := by
    intro tStar tBob hlt
    unfold bobNewEntropyDrop
    simp_rw [Finset.mul_sum, distExpect_finset_sum]
    apply Finset.sum_le_sum; intro k _
    by_cases hk : k.val % 2 = 1
    · rw [if_pos hk]
      let gk : TreeInput T 0 × TreeInput T 1 → (Fin k.val → Bool) × (DeliveredBefore e tBob.val → Bool) :=
        fun xy => ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e) tBob.val xy)
      rw [treeLaw_total_expect gk, treeLaw_total_expect gk]
      apply Finset.sum_le_sum; intro vp _
      by_cases hpos : 0 < ((treeLaw T).map gk).pmf vp
      · apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
        set Pvp := condDist ((treeLaw T).map fun xy => (xy, gk xy)) vp
        obtain ⟨xy0, hxy0⟩ : ∃ xy0, gk xy0 = vp := by
          by_contra hno; push_neg at hno
          have h0 : ((treeLaw T).map gk).pmf vp = 0 := by
            simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy _; simp [hno xy]
          linarith
        have hcut_same : ∀ xy1 xy2, gk xy1 = gk xy2 → cutIdx strat e tStar xy1 ≤ k.val →
            cutIdx strat e tStar xy1 = cutIdx strat e tStar xy2 := by
          intro xy1 xy2 hgk hle_k
          apply cutIdx_eq_of_prefix_and_transcript strat e tStar tBob.val hlt xy1 xy2
          · funext i
            have hmin_le : min (cutIdx strat e tStar xy1) T ≤ k.val := le_trans (min_le_left _ _) hle_k
            rw [← (treeProtocol T).prefix_castLE xy1.1 xy1.2 hmin_le k.isLt.le i,
                ← (treeProtocol T).prefix_castLE xy2.1 xy2.2 hmin_le k.isLt.le i]
            exact congrFun (Prod.ext_iff.mp hgk).1 (Fin.castLE hmin_le i)
          · exact (Prod.ext_iff.mp hgk).2
        set c_lhs : ℝ := if cutIdx strat e tStar xy0 ≤ k.val then min (aliceMinoritySumBefore strat e tStar tBob.val xy0) 1 else 0
        set c_rhs : ℝ := ∑ m : Fin T, if m.val < k.val ∧ m.val % 2 = 0 then
          bitMinProb (strat.noiseless e) m tBob.val xy0 else 0
        have hcl_le_cr : c_lhs ≤ c_rhs := by
          dsimp only [c_lhs, c_rhs]
          by_cases hc : cutIdx strat e tStar xy0 ≤ k.val
          · rw [if_pos hc]
            refine le_trans (min_le_left _ _) ?_
            unfold aliceMinoritySumBefore
            rw [show (∑ m : {m : Fin T // m.val % 2 = 0},
                  if m.1.val < cutIdx strat e tStar xy0 then
                    bitMinProb (strat.noiseless e) m.1 tBob.val xy0 else 0) =
                ∑ m ∈ Finset.univ.filter (fun m : Fin T => m.val % 2 = 0),
                  if m.val < cutIdx strat e tStar xy0 then
                    bitMinProb (strat.noiseless e) m tBob.val xy0 else 0 by
              refine Finset.sum_bij (fun m _ => m.1) (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
                (fun m1 _ m2 _ h => Subtype.ext h)
                (fun m hm => ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)]
            rw [Finset.sum_filter]; apply Finset.sum_le_sum; intro m _
            by_cases hm : m.val % 2 = 0
            · rw [if_pos hm]
              by_cases hltm : m.val < cutIdx strat e tStar xy0
              · rw [if_pos hltm, if_pos ⟨lt_of_lt_of_le hltm hc, hm⟩]
              · rw [if_neg hltm]; split_ifs; exact bitMinProb_nonneg _ _ _ _; exact le_rfl
            · rw [if_neg hm, if_neg (fun h => hm h.2)]
          · rw [if_neg hc]; exact Finset.sum_nonneg fun m _ => by split_ifs; exact bitMinProb_nonneg _ _ _ _; exact le_rfl
        have hlhs_f : distExpect Pvp (fun xy => min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
              if cutIdx strat e tStar xy ≤ k.val ∧ k.val % 2 = 1 then deltaBit (strat.noiseless e) k tBob.val xy else 0) =
            c_lhs * distExpect Pvp (fun xy => deltaBit (strat.noiseless e) k tBob.val xy) := by
          rw [← distExpect_const_mul]; unfold distExpect; apply Finset.sum_congr rfl; intro xy _
          by_cases h0 : Pvp.pmf xy = 0
          · simp [h0]
          · have hgk : gk xy = gk xy0 := (condDist_treeLaw_support gk vp hpos xy h0).trans hxy0.symm
            by_cases hc : cutIdx strat e tStar xy0 ≤ k.val
            · have hceq : cutIdx strat e tStar xy0 = cutIdx strat e tStar xy := hcut_same xy0 xy hgk.symm hc
              have hS_eq : aliceMinoritySumBefore strat e tStar tBob.val xy = aliceMinoritySumBefore strat e tStar tBob.val xy0 := by
                unfold aliceMinoritySumBefore; apply Finset.sum_congr rfl; intro m _
                rw [← hceq]; by_cases hm : m.1.val < cutIdx strat e tStar xy0
                · rw [if_pos hm, if_pos hm]
                  have hmltk : m.1.val ≤ k.val := le_of_lt (lt_of_lt_of_le hm hc)
                  have h1 : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = (treeProtocol T).prefix xy0.1 xy0.2 k.val k.isLt.le :=
                    congrArg Prod.fst hgk
                  have h2 : transcriptBefore (strat.noiseless e) tBob.val xy = transcriptBefore (strat.noiseless e) tBob.val xy0 :=
                    congrArg Prod.snd hgk
                  have hpref_m : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le =
                      (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le := by
                    funext i
                    rw [← (treeProtocol T).prefix_castLE xy.1 xy.2 hmltk k.isLt.le i,
                        ← (treeProtocol T).prefix_castLE xy0.1 xy0.2 hmltk k.isLt.le i, h1]
                  unfold bitMinProb; rw [hpref_m, h2]
                · rw [if_neg hm, if_neg hm]
              dsimp only [c_lhs]; rw [if_pos hc, ← hceq, if_pos ⟨hc, hk⟩, hS_eq]
            · have hcxy : ¬ cutIdx strat e tStar xy ≤ k.val := fun h => hc ((hcut_same xy xy0 hgk h) ▸ h)
              dsimp only [c_lhs]; rw [if_neg hc, if_neg (fun h => hcxy h.1)]; ring
        have hrhs_f : distExpect Pvp (fun xy =>
              (∑ m : Fin T, if m.val < k.val ∧ m.val % 2 = 0 then
                bitMinProb (strat.noiseless e) m tBob.val xy else 0) * deltaBit (strat.noiseless e) k tBob.val xy) =
            c_rhs * distExpect Pvp (fun xy => deltaBit (strat.noiseless e) k tBob.val xy) := by
          rw [← distExpect_const_mul]; unfold distExpect; apply Finset.sum_congr rfl; intro xy _
          by_cases h0 : Pvp.pmf xy = 0
          · simp [h0]
          · have hgk : gk xy = gk xy0 := (condDist_treeLaw_support gk vp hpos xy h0).trans hxy0.symm
            have hsum_eq : (∑ m : Fin T, if m.val < k.val ∧ m.val % 2 = 0 then
                  bitMinProb (strat.noiseless e) m tBob.val xy else 0) = c_rhs := by
              dsimp only [c_rhs]; apply Finset.sum_congr rfl; intro m _
              by_cases hm : m.val < k.val ∧ m.val % 2 = 0
              · rw [if_pos hm, if_pos hm]
                have h1 : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = (treeProtocol T).prefix xy0.1 xy0.2 k.val k.isLt.le :=
                  congrArg Prod.fst hgk
                have h2 : transcriptBefore (strat.noiseless e) tBob.val xy = transcriptBefore (strat.noiseless e) tBob.val xy0 :=
                  congrArg Prod.snd hgk
                have hpref_m : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le =
                    (treeProtocol T).prefix xy0.1 xy0.2 m.val m.isLt.le := by
                  funext i
                  rw [← (treeProtocol T).prefix_castLE xy.1 xy.2 hm.1.le k.isLt.le i,
                      ← (treeProtocol T).prefix_castLE xy0.1 xy0.2 hm.1.le k.isLt.le i, h1]
                unfold bitMinProb; rw [hpref_m, h2]
              · rw [if_neg hm, if_neg hm]
            dsimp only; rw [hsum_eq]
        rw [hlhs_f, hrhs_f]
        exact mul_le_mul_of_nonneg_right hcl_le_cr (deltaBit_expect_nonneg_on_fiber (strat.noiseless e) k tBob.val vp.1 vp.2 hpos)
      · have h0 : ((treeLaw T).map gk).pmf vp = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
        simp [h0]
    · rw [if_neg hk]
      have h0 : (fun xy => min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
          if cutIdx strat e tStar xy ≤ k.val ∧ k.val % 2 = 1 then deltaBit (strat.noiseless e) k tBob.val xy else 0) =
          fun _ => 0 := by funext xy; simp [hk]
      rw [h0, distExpect_const]
  let rhsSlot : Fin N → ℝ := fun t =>
    if ht : e t = false then
      if (strat.noiseless e).schedule ⟨t, ht⟩ = true then
        ∑ k : Fin T, if k.val % 2 = 1 then
          distExpect (treeLaw T) (fun xy =>
            (∑ m : Fin T, if m.val < k.val ∧ m.val % 2 = 0 then
              bitMinProb (strat.noiseless e) m t.val xy else 0) *
            deltaBit (strat.noiseless e) k t.val xy)
        else 0
      else 0 else 0
  have hrhs_nn : ∀ t : Fin N, 0 ≤ rhsSlot t := by
    intro t; dsimp only [rhsSlot]
    split_ifs with ht hB
    · apply Finset.sum_nonneg; intro k _
      by_cases hk : k.val % 2 = 1
      · rw [if_pos hk]
        let gk : TreeInput T 0 × TreeInput T 1 → (Fin k.val → Bool) × (DeliveredBefore e t.val → Bool) :=
          fun xy => ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e) t.val xy)
        rw [treeLaw_total_expect gk]; apply Finset.sum_nonneg; intro vp _
        by_cases hpos : 0 < ((treeLaw T).map gk).pmf vp
        · apply mul_nonneg (ProbDist.nonneg _ _)
          obtain ⟨xy0, hxy0⟩ : ∃ xy0, gk xy0 = vp := by
            by_contra hno; push_neg at hno
            have h0 : ((treeLaw T).map gk).pmf vp = 0 := by
              simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy _; simp [hno xy]
            linarith
          set Pvp := condDist ((treeLaw T).map fun xy => (xy, gk xy)) vp
          set c_rhs : ℝ := ∑ m : Fin T, if m.val < k.val ∧ m.val % 2 = 0 then
            bitMinProb (strat.noiseless e) m t.val xy0 else 0
          have hcr_nn : 0 ≤ c_rhs := Finset.sum_nonneg fun m _ => by split_ifs; exact bitMinProb_nonneg _ _ _ _; exact le_rfl
          have heq_f : distExpect Pvp (fun xy =>
              (∑ m : Fin T, if m.val < k.val ∧ m.val % 2 = 0 then
                bitMinProb (strat.noiseless e) m t.val xy else 0) * deltaBit (strat.noiseless e) k t.val xy) =
              c_rhs * distExpect Pvp (fun xy => deltaBit (strat.noiseless e) k t.val xy) := by
            rw [← distExpect_const_mul]; unfold distExpect; apply Finset.sum_congr rfl; intro xy _
            by_cases h0 : Pvp.pmf xy = 0
            · simp [h0]
            · have hgk : gk xy = gk xy0 := (condDist_treeLaw_support gk vp hpos xy h0).trans hxy0.symm
              have hsum_eq : (∑ m : Fin T, if m.val < k.val ∧ m.val % 2 = 0 then
                    bitMinProb (strat.noiseless e) m t.val xy else 0) = c_rhs := by
                dsimp only [c_rhs]; apply Finset.sum_congr rfl; intro m _
                by_cases hm : m.val < k.val ∧ m.val % 2 = 0
                · rw [if_pos hm, if_pos hm]
                  have h1 : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = (treeProtocol T).prefix xy0.1 xy0.2 k.val k.isLt.le :=
                    congrArg Prod.fst hgk
                  have h2 : transcriptBefore (strat.noiseless e) t.val xy = transcriptBefore (strat.noiseless e) t.val xy0 :=
                    congrArg Prod.snd hgk
                  have hpref_m : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le =
                      (treeProtocol T).prefix xy0.1 xy0.2 m.val m.isLt.le := by
                    funext i
                    rw [← (treeProtocol T).prefix_castLE xy.1 xy.2 hm.1.le k.isLt.le i,
                        ← (treeProtocol T).prefix_castLE xy0.1 xy0.2 hm.1.le k.isLt.le i, h1]
                  unfold bitMinProb; rw [hpref_m, h2]
                · rw [if_neg hm, if_neg hm]
              dsimp only; rw [hsum_eq]
          rw [heq_f]
          exact mul_nonneg hcr_nn (deltaBit_expect_nonneg_on_fiber (strat.noiseless e) k t.val vp.1 vp.2 hpos)
        · have h0 : ((treeLaw T).map gk).pmf vp = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
          simp [h0]
      · rw [if_neg hk]
    · exact le_rfl
    · exact le_rfl
  have hper_r : ∀ r ∈ goodBlocksSafe strat.schedule off L K hK,
      (∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        if e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false then
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
              bobNewEntropyDrop strat e tStar tBob.val xy)
        else 0) ≤
      ∑ tBob ∈ secondHalfBob strat.schedule off L r.val, rhsSlot tBob := by
    intro r _
    by_cases hex : ∃ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false
    · obtain ⟨t0, ht0_mem, ht0_ev⟩ := hex
      have huniq : ∀ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          (e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false) → tStar = t0 := by
        intro tStar htStar hev; by_contra hne
        have htStar_in : inBlock off L r.val tStar := by
          unfold firstHalfAlice at htStar
          have hm := (Finset.mem_filter.mp htStar).2.1; unfold inFirstHalf at hm; unfold inBlock; omega
        have hfalse := ht0_ev.2 tStar htStar_in hne
        rw [hev.1] at hfalse; exact Bool.noConfusion hfalse
      rw [Finset.sum_eq_single t0]
      · rw [if_pos ht0_ev]
        apply Finset.sum_le_sum; intro tBob htBob
        unfold secondHalfBob at htBob; unfold firstHalfAlice at ht0_mem
        have hBob_mem := (Finset.mem_filter.mp htBob).2
        have ht0_lt_Bob : t0.val ≤ tBob.val := by
          have h1 := (Finset.mem_filter.mp ht0_mem).2.1; have h2 := hBob_mem.1
          unfold inFirstHalf at h1; unfold inSecondHalf at h2; omega
        have hBob_in : inBlock off L r.val tBob := by
          have h2 := hBob_mem.1; unfold inSecondHalf at h2; unfold inBlock; omega
        have hBob_ne : tBob ≠ t0 := by
          intro heq; have h1 := (Finset.mem_filter.mp ht0_mem).2.1
          have h2 := hBob_mem.1; subst heq; unfold inFirstHalf at h1; unfold inSecondHalf at h2; omega
        have heBob : e tBob = false := ht0_ev.2 tBob hBob_in hBob_ne
        dsimp only [rhsSlot]; rw [dif_pos heBob]
        have hsch : (strat.noiseless e).schedule ⟨tBob, heBob⟩ = true := hBob_mem.2
        rw [if_pos hsch]
        exact hslot_le t0 tBob ht0_lt_Bob
      · intro tStar htStar hne; rw [if_neg (fun hev => hne (huniq tStar htStar hev))]
      · intro hnot; exfalso; exact hnot ht0_mem
    · push_neg at hex
      have hzero : (∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          if e tStar = true ∧ ∀ t : Fin N, inBlock off L r.val t → t ≠ tStar → e t = false then
            ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
              distExpect (treeLaw T) (fun xy =>
                min (aliceMinoritySumBefore strat e tStar tBob.val xy) 1 *
                bobNewEntropyDrop strat e tStar tBob.val xy)
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro tStar htStar
        rw [if_neg (fun hev => by obtain ⟨t, ht1, ht2, ht3⟩ := hex tStar htStar hev.1; exact ht3 (hev.2 t ht1 ht2))]
      rw [hzero]; exact Finset.sum_nonneg fun tBob _ => hrhs_nn tBob
  refine le_trans (Finset.sum_le_sum hper_r) ?_
  have hdisj : (goodBlocksSafe strat.schedule off L K hK : Set (Fin K)).PairwiseDisjoint
      (fun r => secondHalfBob strat.schedule off L r.val) := by
    intro r1 _ r2 _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht1 ht2
    unfold secondHalfBob at ht1 ht2
    have h1 := (Finset.mem_filter.mp ht1).2.1
    have h2 := (Finset.mem_filter.mp ht2).2.1
    unfold inSecondHalf blockStart at h1 h2
    have hval : r1.val ≠ r2.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · have : 2 * L * r1.val + 2 * L ≤ 2 * L * r2.val := by
        calc 2 * L * r1.val + 2 * L = 2 * L * (r1.val + 1) := by ring
          _ ≤ 2 * L * r2.val := Nat.mul_le_mul_left (2 * L) (Nat.succ_le_of_lt hlt)
      omega
    · have : 2 * L * r2.val + 2 * L ≤ 2 * L * r1.val := by
        calc 2 * L * r2.val + 2 * L = 2 * L * (r2.val + 1) := by ring
          _ ≤ 2 * L * r1.val := Nat.mul_le_mul_left (2 * L) (Nat.succ_le_of_lt hgt)
      omega
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_univ_sum_of_nonneg hrhs_nn

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
