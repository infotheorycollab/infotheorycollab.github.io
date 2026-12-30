import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsLemma7Avg

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Lemma 7 Completion: World-0 Second Term & Full Averaged World-1 Mutual Information Bound -/

/-- Helper properties of `cutIdx`: either `cutIdx < T` and `cutIdx % 2 = 1`, or `cutIdx = T + 1`. -/
theorem cutIdx_cases {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (xy : TreeInput T 0 × TreeInput T 1) :
    (cutIdx strat e tStar xy < T ∧ cutIdx strat e tStar xy % 2 = 1) ∨
    cutIdx strat e tStar xy = T + 1 := by
  unfold cutIdx; dsimp only
  split_ifs with h
  · left
    have hmem := Finset.min'_mem _ h
    exact ⟨(Finset.min' _ h).isLt, (Finset.mem_filter.mp hmem).2.1⟩
  · right; rfl

private theorem stoppedPrefix_eq_bit {n : ℕ} {k1 k2 : Fin (n + 1)}
    {f1 : Fin k1.val → Bool} {f2 : Fin k2.val → Bool}
    (h : (⟨k1, f1⟩ : StoppedPrefix n) = ⟨k2, f2⟩) (i : ℕ) (hi1 : i < k1.val) (hi2 : i < k2.val) :
    f1 ⟨i, hi1⟩ = f2 ⟨i, hi2⟩ := by
  cases h; rfl

/-- `(P_{odd, < m₀}, Y)` determines:
- if `(cutStopLen xy1).val < T / 2`: `cutIdx xy1 = cutIdx xy2 < T` and all path bits `k ≤ cutIdx xy1`;
- if `(cutStopLen xy1).val = T / 2`: the entire path `(treeProtocol T).transcript xy1 = xy2`. -/
theorem prefix_determined_by_stoppedAlice_Y {T N : ℕ} (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (xy1 xy2 : TreeInput T 0 × TreeInput T 1)
    (hY : xy1.2 = xy2.2)
    (hP : stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy1) (alicePathBits hTev xy1) =
          stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy2) (alicePathBits hTev xy2)) :
    (cutStopLen strat e tStar xy1).val = (cutStopLen strat e tStar xy2).val ∧
    ((cutStopLen strat e tStar xy1).val < T / 2 →
      cutIdx strat e tStar xy1 = cutIdx strat e tStar xy2 ∧
      cutIdx strat e tStar xy1 < T ∧ cutIdx strat e tStar xy1 % 2 = 1) ∧
    ∀ k : Fin T, k.val < 2 * (cutStopLen strat e tStar xy1).val →
      (treeProtocol T).transcript xy1.1 xy1.2 k = (treeProtocol T).transcript xy2.1 xy2.2 k := by
  have hlen_fin : cutStopLen strat e tStar xy1 = cutStopLen strat e tStar xy2 := by
    have := congrArg Sigma.fst hP
    simpa [stoppedPrefixOf] using this
  have hlen : (cutStopLen strat e tStar xy1).val = (cutStopLen strat e tStar xy2).val :=
    congrArg Fin.val hlen_fin
  refine ⟨hlen, ?_, ?_⟩
  · intro hlt
    obtain ⟨m, rfl⟩ := hTev
    rcases cutIdx_cases strat e tStar xy1 with ⟨h1lt, h1odd⟩ | h1T <;>
    rcases cutIdx_cases strat e tStar xy2 with ⟨h2lt, h2odd⟩ | h2T
    · unfold cutStopLen at hlen hlt; dsimp only at hlen hlt; omega
    · unfold cutStopLen at hlen hlt; dsimp only at hlen hlt; omega
    · unfold cutStopLen at hlen hlt; dsimp only at hlen hlt; omega
    · unfold cutStopLen at hlen hlt; dsimp only at hlen hlt; omega
  · intro k hk
    suffices hall : ∀ (n : ℕ) (k : Fin T), k.val = n → k.val < 2 * (cutStopLen strat e tStar xy1).val →
        (treeProtocol T).transcript xy1.1 xy1.2 k = (treeProtocol T).transcript xy2.1 xy2.2 k from
      hall k.val k rfl hk
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hkn hklt
      by_cases hev : k.val % 2 = 0
      · have hidx_lt : k.val / 2 < (cutStopLen strat e tStar xy1).val := by omega
        have hidx_lt2 : k.val / 2 < (cutStopLen strat e tStar xy2).val := hlen ▸ hidx_lt
        have hb := stoppedPrefix_eq_bit hP (k.val / 2) hidx_lt hidx_lt2
        unfold bitPrefix alicePathBits at hb; dsimp only at hb
        have hkeq : (⟨2 * (k.val / 2), by obtain ⟨m, rfl⟩ := hTev; have := k.isLt; omega⟩ : Fin T) = k :=
          Fin.ext (by dsimp; omega)
        simpa [hkeq] using hb
      · have hpref : (treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le =
                     (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le := by
          funext i
          rw [← (treeProtocol T).prefix_castLE xy1.1 xy1.2 k.isLt.le le_rfl i,
              ← (treeProtocol T).prefix_castLE xy2.1 xy2.2 k.isLt.le le_rfl i]
          exact ih i.val (hkn ▸ i.isLt) ⟨i.val, lt_trans i.isLt k.isLt⟩ rfl (lt_trans i.isLt hklt)
        rw [(treeProtocol T).transcript_step xy1.1 xy1.2 k, (treeProtocol T).transcript_step xy2.1 xy2.2 k]
        have hodd : k.val % 2 = 1 := by omega
        have heq1 : (fun j : Fin k.val => (treeProtocol T).transcript xy1.1 xy1.2 (Fin.castLE k.isLt.le j)) =
            (treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le := by
          funext j; exact (treeProtocol T).prefix_castLE xy1.1 xy1.2 k.isLt.le le_rfl j
        have heq2 : (fun j : Fin k.val => (treeProtocol T).transcript xy2.1 xy2.2 (Fin.castLE k.isLt.le j)) =
            (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le := by
          funext j; exact (treeProtocol T).prefix_castLE xy2.1 xy2.2 k.isLt.le le_rfl j
        rw [heq1, heq2, hpref]
        simp only [treeProtocol, hodd, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte, hY]

/-- Given `m : Fin T`, `(V_{m-1} = v, B_m = b, Y = y)` and Alice's labels in `childSubtreeNodes T 0 m v b`
uniquely determine the entire path `(treeProtocol T).transcript xy.1 xy.2`. -/
theorem path_determined_by_subtreeX {T : ℕ} (m : Fin T) (v : Fin m.val → Bool) (b : Bool)
    (xy1 xy2 : TreeInput T 0 × TreeInput T 1)
    (hY : xy1.2 = xy2.2)
    (hv1 : (treeProtocol T).prefix xy1.1 xy1.2 m.val m.isLt.le = v)
    (hv2 : (treeProtocol T).prefix xy2.1 xy2.2 m.val m.isLt.le = v)
    (hb1 : (treeProtocol T).transcript xy1.1 xy1.2 m = b)
    (hb2 : (treeProtocol T).transcript xy2.1 xy2.2 m = b)
    (hsub : ∀ u : childSubtreeNodes T 0 m v b, xy1.1.labels u.1 = xy2.1.labels u.1) :
    (treeProtocol T).transcript xy1.1 xy1.2 = (treeProtocol T).transcript xy2.1 xy2.2 := by
  funext k
  suffices hall : ∀ (n : ℕ) (k : Fin T), k.val = n →
      (treeProtocol T).transcript xy1.1 xy1.2 k = (treeProtocol T).transcript xy2.1 xy2.2 k from
    hall k.val k rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hkn
    by_cases hlt : k.val < m.val
    · have h1 := congrFun hv1 ⟨k.val, hlt⟩
      have h2 := congrFun hv2 ⟨k.val, hlt⟩
      have ht1 : (treeProtocol T).prefix xy1.1 xy1.2 m.val m.isLt.le ⟨k.val, hlt⟩ =
          (treeProtocol T).transcript xy1.1 xy1.2 k :=
        ((treeProtocol T).prefix_castLE xy1.1 xy1.2 m.isLt.le le_rfl ⟨k.val, hlt⟩).symm
      have ht2 : (treeProtocol T).prefix xy2.1 xy2.2 m.val m.isLt.le ⟨k.val, hlt⟩ =
          (treeProtocol T).transcript xy2.1 xy2.2 k :=
        ((treeProtocol T).prefix_castLE xy2.1 xy2.2 m.isLt.le le_rfl ⟨k.val, hlt⟩).symm
      rw [← ht1, ← ht2, h1, h2]
    · by_cases heq : k.val = m.val
      · have hkm : k = m := Fin.ext heq; rw [hkm, hb1, hb2]
      · have hgt : m.val < k.val := by omega
        have hpref : (treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le =
                     (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le := by
          funext i
          rw [← (treeProtocol T).prefix_castLE xy1.1 xy1.2 k.isLt.le le_rfl i,
              ← (treeProtocol T).prefix_castLE xy2.1 xy2.2 k.isLt.le le_rfl i]
          exact ih i.val (hkn ▸ i.isLt) ⟨i.val, lt_trans i.isLt k.isLt⟩ rfl
        rw [(treeProtocol T).transcript_step xy1.1 xy1.2 k, (treeProtocol T).transcript_step xy2.1 xy2.2 k]
        have heq1 : (fun j : Fin k.val => (treeProtocol T).transcript xy1.1 xy1.2 (Fin.castLE k.isLt.le j)) =
            (treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le := by
          funext j; exact (treeProtocol T).prefix_castLE xy1.1 xy1.2 k.isLt.le le_rfl j
        have heq2 : (fun j : Fin k.val => (treeProtocol T).transcript xy2.1 xy2.2 (Fin.castLE k.isLt.le j)) =
            (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le := by
          funext j; exact (treeProtocol T).prefix_castLE xy2.1 xy2.2 k.isLt.le le_rfl j
        rw [heq1, heq2, hpref]
        by_cases hev : k.val % 2 = 0
        · simp only [treeProtocol, hev, ↓reduceIte, ↓reduceDIte]
          let node : TreeNode T 0 := ⟨⟨k, hev⟩, (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le⟩
          have hmem : node ∈ childSubtreeNodes T 0 m v b := by
            unfold childSubtreeNodes; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hgt, ?_, ?_⟩
            · dsimp only [node]
              have hc := (treeProtocol T).prefix_castLE xy2.1 xy2.2 k.isLt.le le_rfl ⟨m.val, hgt⟩
              rw [← hc]; exact hb2
            · intro i; dsimp only [node]
              have hc := (treeProtocol T).prefix_castLE xy2.1 xy2.2 hgt.le k.isLt.le i
              rw [hc]; exact congrFun hv2 i
          exact hsub ⟨node, hmem⟩
        · have hodd : k.val % 2 = 1 := by omega
          simp only [treeProtocol, hodd, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte, hY]

private theorem stoppedPrefix_mk_eq {n : ℕ} {k1 k2 : Fin (n + 1)}
    {f1 : Fin k1.val → Bool} {f2 : Fin k2.val → Bool}
    (hk : k1 = k2) (hf : ∀ (i : ℕ) (hi1 : i < k1.val) (hi2 : i < k2.val), f1 ⟨i, hi1⟩ = f2 ⟨i, hi2⟩) :
    (⟨k1, f1⟩ : StoppedPrefix n) = ⟨k2, f2⟩ := by
  subst hk; congr 1; funext i; exact hf i.val i.isLt i.isLt

private lemma simultaneous_prefix_finset_rectangle {T N k j : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (hk : k ≤ T) (path : Fin k → Bool) (bits : DeliveredBefore mask j → Bool) :
    ∃ A : Finset (TreeInput T 0), ∃ B : Finset (TreeInput T 1),
      ∀ x y, ((treeProtocol T).prefix x y k hk, transcriptBefore s j (x, y)) = (path, bits) ↔
        x ∈ A ∧ y ∈ B := by
  obtain ⟨As, Bs, hrect⟩ := simultaneous_prefix_rectangle (treeProtocol T) s hk path bits
  refine ⟨Finset.univ.filter (· ∈ As), Finset.univ.filter (· ∈ Bs), fun x y => ?_⟩
  have hmem := Set.ext_iff.mp hrect (x, y)
  simp only [Set.mem_setOf_eq, Set.mem_prod, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
  rw [Prod.mk.injEq]
  exact (and_congr Iff.rfl funext_iff).trans hmem

set_option maxHeartbeats 400000 in
/-- For a fixed mask `e` and unerased Alice slot `tStar`, the conditional mutual information
`I(P; U_{tStar} | P_{odd, < m₀}, Y, \Pi_{< tStar})` is bounded by the sum over `m` (odd, `m + 1 < T`) of
the expected `subtreeDeficitX` step at `tStar` on `{cutIdx = m}`. -/
theorem fixed_mask_future_mi_le_deficit_step {T N : ℕ} (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (he : e tStar = false) (hA : strat.schedule tStar = false) :
    let s := strat.noiseless e
    let U := fun xy : TreeInput T 0 × TreeInput T 1 => s.transcript xy.1 xy.2 ⟨tStar, he⟩
    let P_odd := fun xy : TreeInput T 0 × TreeInput T 1 =>
      stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy)
    condEntropy ((treeLaw T).map fun xy => (U xy, (P_odd xy, (xy.2, transcriptBefore s tStar.val xy)))) -
    condEntropy ((treeLaw T).map fun xy => (U xy, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s tStar.val xy)))) ≤
    ∑ m : {m : Fin T // m.val % 2 = 1},
      distExpect (treeLaw T) (fun xy =>
        if (cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val then
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (tStar.val + 1)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) tStar.val
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s tStar.val xy)
        else 0) := by
  intro s U P_odd
  have hP_odd_det : ∀ xy1 xy2 : TreeInput T 0 × TreeInput T 1,
      (treeProtocol T).transcript xy1.1 xy1.2 = (treeProtocol T).transcript xy2.1 xy2.2 →
      transcriptBefore s tStar.val xy1 = transcriptBefore s tStar.val xy2 →
      P_odd xy1 = P_odd xy2 := by
    intro xy1 xy2 hP htr
    have hpref_all : ∀ (m : ℕ) (hm : m ≤ T),
        (treeProtocol T).prefix xy1.1 xy1.2 m hm = (treeProtocol T).prefix xy2.1 xy2.2 m hm := by
      intro m hm; funext i
      rw [← (treeProtocol T).prefix_castLE xy1.1 xy1.2 hm le_rfl i,
          ← (treeProtocol T).prefix_castLE xy2.1 xy2.2 hm le_rfl i]
      exact congrFun hP ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
    have hcut : cutIdx strat e tStar xy1 = cutIdx strat e tStar xy2 := by
      rcases cutIdx_cases strat e tStar xy1 with ⟨hc1, _⟩ | hc1T
      · set m1 := cutIdx strat e tStar xy1 with hm1
        exact ((cutIdx_eq_of_prefix_transcript_eq strat e tStar m1 hc1.le xy1 xy2
          (hpref_all m1 hc1.le) htr).mp hm1.symm).symm
      · rcases cutIdx_cases strat e tStar xy2 with ⟨hc2, _⟩ | hc2T
        · exfalso
          set m2 := cutIdx strat e tStar xy2 with hm2
          have h1 := (cutIdx_eq_of_prefix_transcript_eq strat e tStar m2 hc2.le xy1 xy2
            (hpref_all m2 hc2.le) htr).mpr hm2.symm
          omega
        · omega
    have hlen : cutStopLen strat e tStar xy1 = cutStopLen strat e tStar xy2 := by
      unfold cutStopLen; exact Fin.ext (by dsimp; rw [hcut])
    have hal : alicePathBits hTev xy1 = alicePathBits hTev xy2 := by
      funext i; unfold alicePathBits; exact congrFun hP _
    dsimp only [P_odd]; rw [hlen, hal]
  -- So `condEntropy (U | P, Y, \Pi) = condEntropy (U | P, P_odd, Y, \Pi)`!
  have h2_eq : condEntropy ((treeLaw T).map fun xy =>
        (U xy, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s tStar.val xy)))) =
      condEntropy ((treeLaw T).map fun xy =>
        (U xy, ((treeProtocol T).transcript xy.1 xy.2, (P_odd xy, (xy.2, transcriptBefore s tStar.val xy))))) := by
    have hle1 := condEntropy_map_snd_le ((treeLaw T).map fun xy =>
        (U xy, ((treeProtocol T).transcript xy.1 xy.2, (P_odd xy, (xy.2, transcriptBefore s tStar.val xy)))))
      (fun q => (q.1, q.2.2))
    rw [probDist_map_map] at hle1
    -- Reverse direction: construct a function `g` recovering `P_odd` from `(P, Y, \Pi)`!
    let g : ((Fin T → Bool) × (TreeInput T 1 × (DeliveredBefore e tStar.val → Bool))) →
        ((Fin T → Bool) × (StoppedPrefix (T / 2) × (TreeInput T 1 × (DeliveredBefore e tStar.val → Bool)))) :=
      fun q =>
        if h : ∃ xy : TreeInput T 0 × TreeInput T 1,
            ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s tStar.val xy)) = q then
          (q.1, (P_odd (Classical.choose h), q.2))
        else (q.1, (stoppedPrefixOf (fun _ => ⟨0, Nat.zero_lt_succ _⟩) (fun _ => false), q.2))
    have hle2 := condEntropy_map_snd_le ((treeLaw T).map fun xy =>
        (U xy, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s tStar.val xy)))) g
    rw [probDist_map_map] at hle2
    have hcomp : ((fun p : Bool × _ => (p.1, g p.2)) ∘ fun xy =>
        (U xy, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s tStar.val xy)))) =
        (fun xy => (U xy, ((treeProtocol T).transcript xy.1 xy.2, (P_odd xy, (xy.2, transcriptBefore s tStar.val xy))))) := by
      funext xy; dsimp only [Function.comp_def, g]
      have hex : ∃ xy' : TreeInput T 0 × TreeInput T 1,
          ((treeProtocol T).transcript xy'.1 xy'.2, (xy'.2, transcriptBefore s tStar.val xy')) =
          ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s tStar.val xy)) := ⟨xy, rfl⟩
      rw [dif_pos hex]
      have hspec := Classical.choose_spec hex
      have hP' := congrArg Prod.fst hspec
      have htr' := congrArg (fun p => p.2.2) hspec
      rw [hP_odd_det _ _ hP' htr']
    rw [hcomp] at hle2
    exact le_antisymm hle2 hle1
  rw [h2_eq]
  -- Step 2: Express LHS as `∑ w, P(W = w) * (H(U | W = w) - H(U | P, W = w))` where `W = (P_odd, Y, \Pi_{< tStar})`,
  -- and bound each fiber `w`!
  let W := fun xy : TreeInput T 0 × TreeInput T 1 => (P_odd xy, (xy.2, transcriptBefore s tStar.val xy))
  -- Expand both conditional entropies using `condEntropy_eq_expect` and group by `W xy = w`!
  -- Actually, on each fiber `W xy = w` with positive probability:
  -- Let `Q_w := condDist ((treeLaw T).map fun xy => (xy, W xy)) w`.
  -- Then `LHS = ∑ w, ((treeLaw T).map W).pmf w * (shannonEntropy (Q_w.map U) - condEntropy (Q_w.map fun xy => (U xy, (treeProtocol T).transcript xy.1 xy.2)))`!
  -- Let's prove this fiber decomposition cleanly:
  have hfiber : ∀ {γ : Type} [Fintype γ] (Z : (TreeInput T 0 × TreeInput T 1) → γ),
      condEntropy ((treeLaw T).map fun xy => (U xy, (Z xy, W xy))) =
      ∑ w, ((treeLaw T).map W).pmf w *
        condEntropy ((condDist ((treeLaw T).map fun xy => (xy, W xy)) w).map fun xy => (U xy, Z xy)) := by
    intro γ _ Z
    rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
    unfold distExpect
    have hsplit : ∀ xy : TreeInput T 0 × TreeInput T 1,
        (treeLaw T).pmf xy * shannonEntropy (condDist ((treeLaw T).map fun xy' => (U xy', (Z xy', W xy'))) (Z xy, W xy)) =
        ∑ w, if W xy = w then (treeLaw T).pmf xy *
          shannonEntropy (condDist ((treeLaw T).map fun xy' => (U xy', (Z xy', W xy'))) (Z xy, w)) else 0 := by
      intro xy; rw [Finset.sum_eq_single (W xy)]
      · simp
      · intro w _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun xy _ => hsplit xy, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    by_cases hw0 : ((treeLaw T).map W).pmf w = 0
    · rw [hw0, zero_mul]; apply Finset.sum_eq_zero; intro xy _
      by_cases hW : W xy = w
      · have hxy0 : (treeLaw T).pmf xy = 0 := by
          have hle := Finset.single_le_sum
            (f := fun xy' => if W xy' = w then (treeLaw T).pmf xy' else 0)
            (fun xy' _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl) (Finset.mem_univ xy)
          simp only [hW, ↓reduceIte] at hle
          have hmp : ((treeLaw T).map W).pmf w = ∑ xy', if W xy' = w then (treeLaw T).pmf xy' else 0 := by
            unfold ProbDist.map; apply Finset.sum_congr rfl; intro a _; split_ifs <;> rfl
          linarith [ProbDist.nonneg (treeLaw T) xy]
        rw [if_pos hW, hxy0, zero_mul]
      · rw [if_neg hW]
    · have hw_pos : 0 < ((treeLaw T).map W).pmf w := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hw0)
      have hsnd_w : ((treeLaw T).map fun xy => (xy, W xy)).snd.pmf w = ((treeLaw T).map W).pmf w := by
        rw [probDist_map_snd]
      rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]; unfold distExpect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro xy _
      by_cases hW : W xy = w
      · rw [if_pos hW]
        have hpmf_cd : (condDist ((treeLaw T).map fun xy' => (xy', W xy')) w).pmf xy =
            (treeLaw T).pmf xy / ((treeLaw T).map W).pmf w := by
          rw [condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w]
          congr 1; simp only [ProbDist.map]
          rw [Finset.sum_eq_single xy]
          · simp [hW]
          · intro xy' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hpmf_cd, ← mul_assoc, mul_div_cancel₀ _ hw0]
        by_cases hxy0 : (treeLaw T).pmf xy = 0
        · simp [hxy0]
        have hxy_pos : 0 < (treeLaw T).pmf xy := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hxy0)
        congr 1; congr 1
        -- `condDist (U, (Z, W)) (Z xy, w) = condDist (Q_w.map (U, Z)) (Z xy)`!
        have hpos1 : 0 < ((treeLaw T).map fun xy' => (U xy', (Z xy', W xy'))).snd.pmf (Z xy, w) := by
          rw [probDist_map_snd]; simp only [ProbDist.map]
          have hle := Finset.single_le_sum
            (f := fun xy' => if (Z xy', W xy') = (Z xy, w) then (treeLaw T).pmf xy' else 0)
            (fun xy' _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl) (Finset.mem_univ xy)
          simp only [hW, ↓reduceIte] at hle
          exact lt_of_lt_of_le hxy_pos (by convert hle)
        have hpos2 : 0 < ((condDist ((treeLaw T).map fun xy' => (xy', W xy')) w).map fun xy' => (U xy', Z xy')).snd.pmf (Z xy) := by
          rw [probDist_map_snd]; simp only [ProbDist.map]
          have hle := Finset.single_le_sum
            (f := fun xy' => if Z xy' = Z xy then (condDist ((treeLaw T).map fun xy'' => (xy'', W xy'')) w).pmf xy' else 0)
            (fun xy' _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl) (Finset.mem_univ xy)
          simp only [↓reduceIte, hpmf_cd] at hle
          exact lt_of_lt_of_le (div_pos hxy_pos hw_pos) hle
        apply probDist_eq_of_pmf'; intro u
        rw [condDist_pmf _ hpos1, condDist_pmf _ hpos2, probDist_map_snd, probDist_map_snd]
        set Qw' := condDist ((treeLaw T).map fun xy' => (xy', W xy')) w
        set pW := ((treeLaw T).map W).pmf w
        have hnum : (Qw'.map fun xy' => (U xy', Z xy')).pmf (u, Z xy) =
            ((treeLaw T).map fun xy' => (U xy', (Z xy', W xy'))).pmf (u, (Z xy, w)) / pW := by
          simp only [ProbDist.map, Finset.sum_div]
          apply Finset.sum_congr rfl; intro xy' _
          by_cases hW' : W xy' = w
          · have hpmf' : Qw'.pmf xy' = (treeLaw T).pmf xy' / pW := by
              rw [condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w]; congr 1; simp only [ProbDist.map]
              rw [Finset.sum_eq_single xy']; · simp [hW']
              · intro xy'' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            by_cases hUZ : (U xy', Z xy') = (u, Z xy)
            · have h1 : (U xy', (Z xy', W xy')) = (u, (Z xy, w)) := by
                rw [Prod.mk.injEq] at hUZ ⊢; exact ⟨hUZ.1, Prod.ext hUZ.2 hW'⟩
              rw [if_pos hUZ, if_pos h1, hpmf']
            · have h1 : (U xy', (Z xy', W xy')) ≠ (u, (Z xy, w)) := fun heq =>
                hUZ (Prod.ext (congrArg (fun p : Bool × (γ × _) => p.1) heq) (congrArg (fun p : Bool × (γ × _) => p.2.1) heq))
              rw [if_neg hUZ, if_neg h1, zero_div]
          · have hpmf' : Qw'.pmf xy' = 0 := by
              rw [condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w]
              have h0 : ((treeLaw T).map fun xy'' => (xy'', W xy'')).pmf (xy', w) = 0 := by
                simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy'' _ => by
                  by_cases he : xy'' = xy'; · subst he; simp [hW']
                  · simp [he]
              simp [h0]
            have h1 : (U xy', (Z xy', W xy')) ≠ (u, (Z xy, w)) := fun heq =>
              hW' (congrArg (fun p : Bool × (γ × _) => p.2.2) heq)
            rw [if_neg h1, zero_div, hpmf']; simp
        have hden : (Qw'.map fun xy' => Z xy').pmf (Z xy) =
            ((treeLaw T).map fun xy' => (Z xy', W xy')).pmf (Z xy, w) / pW := by
          simp only [ProbDist.map, Finset.sum_div]
          apply Finset.sum_congr rfl; intro xy' _
          by_cases hW' : W xy' = w
          · have hpmf' : Qw'.pmf xy' = (treeLaw T).pmf xy' / pW := by
              rw [condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w]; congr 1; simp only [ProbDist.map]
              rw [Finset.sum_eq_single xy']; · simp [hW']
              · intro xy'' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            by_cases hZ : Z xy' = Z xy
            · have h1 : (Z xy', W xy') = (Z xy, w) := Prod.ext hZ hW'
              rw [if_pos hZ, if_pos h1, hpmf']
            · have h1 : (Z xy', W xy') ≠ (Z xy, w) := fun heq => hZ (congrArg Prod.fst heq)
              rw [if_neg hZ, if_neg h1, zero_div]
          · have hpmf' : Qw'.pmf xy' = 0 := by
              rw [condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w]
              have h0 : ((treeLaw T).map fun xy'' => (xy'', W xy'')).pmf (xy', w) = 0 := by
                simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy'' _ => by
                  by_cases he : xy'' = xy'; · subst he; simp [hW']
                  · simp [he]
              simp [h0]
            have h1 : (Z xy', W xy') ≠ (Z xy, w) := fun heq => hW' (congrArg Prod.snd heq)
            rw [if_neg h1, zero_div, hpmf']; simp
        rw [hnum, hden, div_div_div_cancel_right₀ hw0]
      · rw [if_neg hW]
        have hpmf0 : (condDist ((treeLaw T).map fun xy' => (xy', W xy')) w).pmf xy = 0 := by
          rw [condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w]
          have h0 : ((treeLaw T).map fun xy' => (xy', W xy')).pmf (xy, w) = 0 := by
            simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy' _ => by
              by_cases he : xy' = xy; · subst he; simp [hW]
              · simp [he]
          simp [h0]
        simp [hpmf0]
  -- Apply `hfiber` to `Z = fun _ => ()` (gives `H(U | W)`) and `Z = P` (gives `H(U | P, W)`):
  have h1_fib : condEntropy ((treeLaw T).map fun xy => (U xy, W xy)) =
      ∑ w, ((treeLaw T).map W).pmf w *
        condEntropy ((condDist ((treeLaw T).map fun xy => (xy, W xy)) w).map fun xy => (U xy, ())) := by
    have heqv := condEntropy_map_equiv_snd ((treeLaw T).map fun xy => (U xy, ((), W xy))) (Equiv.punitProd _)
    rw [probDist_map_map] at heqv
    simp only [Function.comp_def, Equiv.punitProd_apply] at heqv
    rw [heqv]; exact hfiber (fun _ => ())
  have h2_fib := hfiber (fun xy => (treeProtocol T).transcript xy.1 xy.2)
  rw [h1_fib, h2_fib, ← Finset.sum_sub_distrib]
  -- Also rewrite RHS as a sum over `w`!
  have hrhs_fib : ∑ m : {m : Fin T // m.val % 2 = 1},
      distExpect (treeLaw T) (fun xy =>
        if (cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val then
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (tStar.val + 1)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) tStar.val
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s tStar.val xy)
        else 0) =
      ∑ w, ((treeLaw T).map W).pmf w *
        ∑ m : {m : Fin T // m.val % 2 = 1},
          distExpect (condDist ((treeLaw T).map fun xy => (xy, W xy)) w) (fun xy =>
            if (cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val then
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (tStar.val + 1)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) tStar.val
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s tStar.val xy)
            else 0) := by
    have hlaw : ∀ (F : TreeInput T 0 × TreeInput T 1 → ℝ),
        distExpect (treeLaw T) F =
        ∑ w, ((treeLaw T).map W).pmf w * distExpect (condDist ((treeLaw T).map fun xy => (xy, W xy)) w) F := by
      intro F; unfold distExpect
      have hsp : ∀ xy, (treeLaw T).pmf xy * F xy = ∑ w, if W xy = w then (treeLaw T).pmf xy * F xy else 0 := fun xy => by
        rw [Finset.sum_eq_single (W xy)]; · simp
        · intro w _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun xy _ => hsp xy, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      by_cases hw0 : ((treeLaw T).map W).pmf w = 0
      · rw [hw0, zero_mul]; apply Finset.sum_eq_zero; intro xy _
        by_cases hW : W xy = w
        · have hxy0 : (treeLaw T).pmf xy = 0 := by
            have hle := Finset.single_le_sum
              (f := fun xy' => if W xy' = w then (treeLaw T).pmf xy' else 0)
              (fun xy' _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl) (Finset.mem_univ xy)
            simp only [hW, ↓reduceIte] at hle
            have hmp : ((treeLaw T).map W).pmf w = ∑ xy', if W xy' = w then (treeLaw T).pmf xy' else 0 := by
              unfold ProbDist.map; apply Finset.sum_congr rfl; intro a _; split_ifs <;> rfl
            linarith [ProbDist.nonneg (treeLaw T) xy]
          rw [if_pos hW, hxy0, zero_mul]
        · rw [if_neg hW]
      · have hw_pos : 0 < ((treeLaw T).map W).pmf w := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hw0)
        have hsnd_w : ((treeLaw T).map fun xy => (xy, W xy)).snd.pmf w = ((treeLaw T).map W).pmf w := by
          rw [probDist_map_snd]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xy _
        by_cases hW : W xy = w
        · rw [if_pos hW]
          have hpmf_cd : (condDist ((treeLaw T).map fun xy' => (xy', W xy')) w).pmf xy =
              (treeLaw T).pmf xy / ((treeLaw T).map W).pmf w := by
            rw [condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w]; congr 1; simp only [ProbDist.map]
            rw [Finset.sum_eq_single xy]; · simp [hW]
            · intro xy' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hpmf_cd, ← mul_assoc, mul_div_cancel₀ _ hw0]
        · rw [if_neg hW]
          have hpmf0 : (condDist ((treeLaw T).map fun xy' => (xy', W xy')) w).pmf xy = 0 := by
            rw [condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w]
            have h0 : ((treeLaw T).map fun xy' => (xy', W xy')).pmf (xy, w) = 0 := by
              simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy' _ => by
                by_cases he : xy' = xy; · subst he; simp [hW]
                · simp [he]
            simp [h0]
          simp [hpmf0]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _; exact hlaw _
  rw [hrhs_fib]
  apply Finset.sum_le_sum; intro w _
  rw [← mul_sub]
  by_cases hw0 : ((treeLaw T).map W).pmf w = 0
  · simp [hw0]
  have hw_pos : 0 < ((treeLaw T).map W).pmf w := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hw0)
  apply mul_le_mul_of_nonneg_left _ hw_pos.le
  -- Pick a representative `xy0` with `W xy0 = w`!
  have hex0 : ∃ xy0 : TreeInput T 0 × TreeInput T 1, W xy0 = w := by
    by_contra hall; push Not at hall
    have h0 : ((treeLaw T).map W).pmf w = 0 := by
      simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy _ => by simp [hall xy]
    exact hw0 h0
  obtain ⟨xy0, hxy0⟩ := hex0
  set Qw := condDist ((treeLaw T).map fun xy => (xy, W xy)) w
  have hsnd_w : ((treeLaw T).map fun xy => (xy, W xy)).snd.pmf w = ((treeLaw T).map W).pmf w := by
    rw [probDist_map_snd]
  have hQw_supp : ∀ xy, Qw.pmf xy > 0 → W xy = w := by
    intro xy hpos; by_contra hne
    have h0 : Qw.pmf xy = 0 := by
      rw [condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w]
      have hnum0 : ((treeLaw T).map fun xy' => (xy', W xy')).pmf (xy, w) = 0 := by
        simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy' _ => by
          by_cases he : xy' = xy; · subst he; simp [hne]
          · simp [he]
      simp [hnum0]
    linarith
  -- Case split on whether `(cutStopLen strat e tStar xy0).val < T / 2`!
  by_cases hstop_lt : (cutStopLen strat e tStar xy0).val < T / 2
  · have hdet0 := (prefix_determined_by_stoppedAlice_Y hTev strat e tStar xy0 xy0 rfl rfl).2.1 hstop_lt
    let m0 : {m : Fin T // m.val % 2 = 1} := ⟨⟨cutIdx strat e tStar xy0, hdet0.2.1⟩, hdet0.2.2⟩
    have hm0_2len : m0.1.val < 2 * (cutStopLen strat e tStar xy0).val := by
      have hm0_eq : m0.1.val = cutIdx strat e tStar xy0 := rfl
      unfold cutStopLen at hstop_lt ⊢; dsimp only at hstop_lt ⊢; omega
    -- On `Qw`, `cutStopLen < T / 2` and `cutIdx = m0.1.val` everywhere!
    have hcut_const : ∀ xy, Qw.pmf xy > 0 →
        (cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m0.1.val := by
      intro xy hpos
      have hW := (hQw_supp xy hpos).trans hxy0.symm
      have hdet := prefix_determined_by_stoppedAlice_Y hTev strat e tStar xy xy0
        (congrArg (fun q => q.2.1) hW) (congrArg Prod.fst hW)
      have hlt : (cutStopLen strat e tStar xy).val < T / 2 := hdet.1.symm ▸ hstop_lt
      exact ⟨hlt, (hdet.2.1 hlt).1⟩
    -- So the RHS sum collapses to the single term `m = m0`!
    have hrhs_m0 : ∑ m : {m : Fin T // m.val % 2 = 1},
        distExpect Qw (fun xy =>
          if (cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val then
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (tStar.val + 1)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) tStar.val
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s tStar.val xy)
          else 0) =
        distExpect Qw (fun xy =>
          subtreeDeficitX s m0.1 ((treeProtocol T).transcript xy.1 xy.2 m0.1) (tStar.val + 1)
            ((treeProtocol T).prefix xy.1 xy.2 m0.1.val m0.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
          subtreeDeficitX s m0.1 ((treeProtocol T).transcript xy.1 xy.2 m0.1) tStar.val
            ((treeProtocol T).prefix xy.1 xy.2 m0.1.val m0.1.isLt.le) (transcriptBefore s tStar.val xy)) := by
      rw [Finset.sum_eq_single m0]
      · unfold distExpect; apply Finset.sum_congr rfl; intro xy _
        rcases (Qw.nonneg xy).eq_or_lt with h0 | hpos
        · simp [← h0]
        · dsimp only; rw [if_pos (hcut_const xy hpos)]
      · intro m _ hne; unfold distExpect; apply Finset.sum_eq_zero; intro xy _
        rcases (Qw.nonneg xy).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hne' : ¬ ((cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val) := by
            rintro ⟨_, heq⟩; rw [(hcut_const xy hpos).2] at heq; exact hne (Subtype.ext (Fin.ext heq.symm))
          dsimp only; rw [if_neg hne', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs_m0]
    -- Fix `v := prefix xy0 m0`, `b := transcript xy0 m0`, `π := transcriptBefore s tStar xy0`:
    set v := (treeProtocol T).prefix xy0.1 xy0.2 m0.1.val m0.1.isLt.le
    set b := (treeProtocol T).transcript xy0.1 xy0.2 m0.1
    set π := transcriptBefore s tStar.val xy0
    have hvbπ : ∀ xy, Qw.pmf xy > 0 →
        (treeProtocol T).prefix xy.1 xy.2 m0.1.val m0.1.isLt.le = v ∧
        (treeProtocol T).transcript xy.1 xy.2 m0.1 = b ∧
        transcriptBefore s tStar.val xy = π ∧
        xy.2 = xy0.2 := by
      intro xy hpos
      have hW := (hQw_supp xy hpos).trans hxy0.symm
      have hY : xy.2 = xy0.2 := congrArg (fun q => q.2.1) hW
      have htr : transcriptBefore s tStar.val xy = π := congrArg (fun q => q.2.2) hW
      have hdet := prefix_determined_by_stoppedAlice_Y hTev strat e tStar xy xy0 hY (congrArg Prod.fst hW)
      refine ⟨?_, ?_, htr, hY⟩
      · funext i; dsimp only [v]
        rw [← (treeProtocol T).prefix_castLE xy.1 xy.2 m0.1.isLt.le le_rfl i,
            ← (treeProtocol T).prefix_castLE xy0.1 xy0.2 m0.1.isLt.le le_rfl i]
        exact hdet.2.2 ⟨i.val, lt_trans i.isLt m0.1.isLt⟩ (by rw [hdet.1]; exact lt_trans i.isLt hm0_2len)
      · exact hdet.2.2 m0.1 (by rw [hdet.1]; exact hm0_2len)
    -- Step A: On `Qw`, `P` is a deterministic function of `X_{sub(v, b)}` (by `path_determined_by_subtreeX`),
    -- so `H(U | X_{sub(v, b)}) ≤ H(U | P)` under `Qw`!
    let Xsub : (TreeInput T 0 × TreeInput T 1) → (childSubtreeNodes T 0 m0.1 v b → Bool) :=
      fun xy u => xy.1.labels u.1
    have hH_Xsub_le_P : condEntropy (Qw.map fun xy => (U xy, Xsub xy)) ≤
        condEntropy (Qw.map fun xy => (U xy, (treeProtocol T).transcript xy.1 xy.2)) := by
      let recP : (childSubtreeNodes T 0 m0.1 v b → Bool) → (Fin T → Bool) := fun lbl =>
        if h : ∃ xy : TreeInput T 0 × TreeInput T 1, Qw.pmf xy > 0 ∧ Xsub xy = lbl then
          (treeProtocol T).transcript (Classical.choose h).1 (Classical.choose h).2
        else fun _ => false
      have hdp := condEntropy_map_snd_le (Qw.map fun xy => (U xy, Xsub xy)) recP
      rw [probDist_map_map] at hdp
      have heq_dist : (Qw.map ((fun p : Bool × _ => (p.1, recP p.2)) ∘ fun xy => (U xy, Xsub xy))) =
          (Qw.map fun xy => (U xy, (treeProtocol T).transcript xy.1 xy.2)) := by
        apply probDist_eq_of_pmf'; intro q; simp only [ProbDist.map, Function.comp_def]
        apply Finset.sum_congr rfl; intro xy _
        rcases (Qw.nonneg xy).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hex : ∃ xy', Qw.pmf xy' > 0 ∧ Xsub xy' = Xsub xy := ⟨xy, hpos, rfl⟩
          have hspec := Classical.choose_spec hex
          have h1 := hvbπ (Classical.choose hex) hspec.1
          have h2 := hvbπ xy hpos
          have hPeq : recP (Xsub xy) = (treeProtocol T).transcript xy.1 xy.2 := by
            dsimp only [recP]; rw [dif_pos hex]
            exact path_determined_by_subtreeX m0.1 v b (Classical.choose hex) xy
              (h1.2.2.2.trans h2.2.2.2.symm) h1.1 h2.1 h1.2.1 h2.2.1 (fun u => congrFun hspec.2 u)
          by_cases hq : (U xy, (treeProtocol T).transcript xy.1 xy.2) = q <;> simp [hPeq, hq]
      rw [heq_dist] at hdp; exact hdp
    -- Step B: By chain rule on `Qw`, `H(U | ()) - H(U | Xsub) = H(Xsub | ()) - H(Xsub | U)`!
    have hmi_symm : condEntropy (Qw.map fun xy => (U xy, ())) - condEntropy (Qw.map fun xy => (U xy, Xsub xy)) =
        shannonEntropy (Qw.map Xsub) - condEntropy (Qw.map fun xy => (Xsub xy, U xy)) := by
      have hp1 := condEntropy_pair (Qw.map fun xy => (U xy, (Xsub xy, ())))
      have hp2 := condEntropy_pair (Qw.map fun xy => (Xsub xy, (U xy, ())))
      have hsw := condEntropy_map_equiv_fst (Qw.map fun xy => ((U xy, Xsub xy), ())) (Equiv.prodComm _ _)
      simp_rw [probDist_map_map] at hp1 hp2 hsw
      dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hsw
      have hunit : ∀ {α : Type} [Fintype α] (f : (TreeInput T 0 × TreeInput T 1) → α),
          condEntropy (Qw.map fun xy => (f xy, ())) = shannonEntropy (Qw.map f) := by
        intro α _ f
        have hpr : (Qw.map fun xy => (f xy, ())) = (Qw.map f).prod (ProbDist.uniform : ProbDist Unit) := by
          apply probDist_eq_of_pmf'; intro ⟨a, ⟨⟩⟩
          simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_unit, Nat.cast_one, div_one, mul_one]
          apply Finset.sum_congr rfl; intro xy _; simp
        rw [hpr, condEntropy_prod]
      have hdrop1 := condEntropy_map_equiv_snd (Qw.map fun xy => (U xy, (Xsub xy, ()))) (Equiv.prodPUnit _)
      have hdrop2 := condEntropy_map_equiv_snd (Qw.map fun xy => (Xsub xy, (U xy, ()))) (Equiv.prodPUnit _)
      rw [probDist_map_map] at hdrop1 hdrop2
      simp only [Function.comp_def, Equiv.prodPUnit_apply] at hdrop1 hdrop2
      rw [hunit Xsub] at hp1
      linarith
    -- Step C: Identify `Qw`'s `X`-marginal with `uniformOn A` from the rectangle `(V_{m0-1} = v, \Pi_{< tStar} = π)`!
    obtain ⟨A, B, hrect⟩ := simultaneous_prefix_finset_rectangle s m0.1.isLt.le v π
    have hxy0_in : xy0.1 ∈ A ∧ xy0.2 ∈ B := (hrect xy0.1 xy0.2).mp rfl
    have hA_ne : A.Nonempty := ⟨xy0.1, hxy0_in.1⟩
    have hB_ne : B.Nonempty := ⟨xy0.2, hxy0_in.2⟩
    have hW_iff_A : ∀ x : TreeInput T 0, W (x, xy0.2) = w ↔ x ∈ A := by
      intro x; constructor
      · intro hWx
        have hW' := hWx.trans hxy0.symm
        have hdet := prefix_determined_by_stoppedAlice_Y hTev strat e tStar (x, xy0.2) xy0 rfl (congrArg Prod.fst hW')
        have htr : transcriptBefore s tStar.val (x, xy0.2) = π := congrArg (fun q => q.2.2) hW'
        have hvx : (treeProtocol T).prefix x xy0.2 m0.1.val m0.1.isLt.le = v := by
          funext i; dsimp only [v]
          rw [← (treeProtocol T).prefix_castLE x xy0.2 m0.1.isLt.le le_rfl i,
              ← (treeProtocol T).prefix_castLE xy0.1 xy0.2 m0.1.isLt.le le_rfl i]
          exact hdet.2.2 ⟨i.val, lt_trans i.isLt m0.1.isLt⟩ (by rw [hdet.1]; exact lt_trans i.isLt hm0_2len)
        exact ((hrect x xy0.2).mp (Prod.ext hvx htr)).1
      · intro hxA
        have hvp := (hrect x xy0.2).mpr ⟨hxA, hxy0_in.2⟩
        have hvx : (treeProtocol T).prefix x xy0.2 m0.1.val m0.1.isLt.le = v := congrArg Prod.fst hvp
        have htr : transcriptBefore s tStar.val (x, xy0.2) = π := congrArg Prod.snd hvp
        have hcut : cutIdx strat e tStar (x, xy0.2) = m0.1.val :=
          (cutIdx_eq_of_prefix_transcript_eq strat e tStar m0.1.val m0.1.isLt.le (x, xy0.2) xy0 hvx htr).mpr rfl
        have hPodd : P_odd (x, xy0.2) = P_odd xy0 := by
          dsimp only [P_odd]; unfold stoppedPrefixOf
          have hlen : cutStopLen strat e tStar (x, xy0.2) = cutStopLen strat e tStar xy0 :=
            Fin.ext (by unfold cutStopLen; dsimp; rw [hcut])
          refine stoppedPrefix_mk_eq hlen (fun i hi1 hi2 => ?_)
          unfold bitPrefix alicePathBits; dsimp only
          have h2i : 2 * i < m0.1.val := by
            have hm0_odd := m0.2
            have hm0_eq : m0.1.val = cutIdx strat e tStar xy0 := rfl
            unfold cutStopLen at hi2 hstop_lt; dsimp only at hi2 hstop_lt; omega
          have h1 := (treeProtocol T).prefix_castLE x xy0.2 m0.1.isLt.le le_rfl ⟨2 * i, h2i⟩
          have h2 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 m0.1.isLt.le le_rfl ⟨2 * i, h2i⟩
          exact h1.trans ((congrFun hvx ⟨2 * i, h2i⟩).trans h2.symm)
        rw [← hxy0]; exact Prod.ext hPodd (Prod.ext rfl htr)
    -- Therefore `Qw.map Prod.fst = uniformOn A hA_ne`!
    have hQw_fst : Qw.map Prod.fst = uniformOn A hA_ne := by
      apply probDist_eq_of_pmf'; intro x
      have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_ne.card_pos
      have htot : ((treeLaw T).map W).pmf w = (A.card : ℝ) / ((Fintype.card (TreeInput T 0) : ℝ) * (Fintype.card (TreeInput T 1) : ℝ)) := by
        simp only [ProbDist.map, treeLaw, ProbDist.uniform, Fintype.card_prod, Nat.cast_mul]
        rw [Fintype.sum_prod_type]
        have hsum_y : ∀ x' : TreeInput T 0,
            (∑ y' : TreeInput T 1, if W (x', y') = w then (1 : ℝ) / ((Fintype.card (TreeInput T 0) : ℝ) * (Fintype.card (TreeInput T 1) : ℝ)) else 0) =
            if x' ∈ A then (1 : ℝ) / ((Fintype.card (TreeInput T 0) : ℝ) * (Fintype.card (TreeInput T 1) : ℝ)) else 0 := by
          intro x'
          rw [Finset.sum_eq_single xy0.2]
          · by_cases h : x' ∈ A
            · rw [if_pos ((hW_iff_A x').mpr h), if_pos h]
            · rw [if_neg (fun hW => h ((hW_iff_A x').mp hW)), if_neg h]
          · intro y' _ hne
            have hWne : W (x', y') ≠ w := fun hW => hne (congrArg (fun q => q.2.1) (hW.trans hxy0.symm))
            rw [if_neg hWne]
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ x' : TreeInput T 0, if x' ∈ A then (1 : ℝ) / ((Fintype.card (TreeInput T 0) : ℝ) * (Fintype.card (TreeInput T 1) : ℝ)) else 0)
        · exact Finset.sum_congr rfl fun x' _ => by
            rw [← hsum_y x']; apply Finset.sum_congr rfl; intro y' _; split_ifs <;> simp [ProbDist.prod] <;> ring
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      simp only [ProbDist.map, uniformOn]
      rw [Fintype.sum_prod_type]
      have honly : (∑ y' : TreeInput T 1, if (x, y').1 = x then Qw.pmf (x, y') else 0) = Qw.pmf (x, xy0.2) := by
        rw [Finset.sum_eq_single xy0.2]
        · simp
        · intro y' _ hne; simp only [↓reduceIte]
          by_contra hnz
          have hpos : Qw.pmf (x, y') > 0 := lt_of_le_of_ne (Qw.nonneg _) (Ne.symm hnz)
          exact hne (hvbπ (x, y') hpos).2.2.2
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_eq_single x]
      · trans (Qw.pmf (x, xy0.2))
        · rw [← honly]; apply Finset.sum_congr rfl; intro y' _; simp
        by_cases hx : x ∈ A
        · rw [if_pos hx, condDist_pmf _ (hsnd_w ▸ hw_pos), hsnd_w, htot]
          have hnum : ((treeLaw T).map fun xy' => (xy', W xy')).pmf ((x, xy0.2), w) =
              1 / ((Fintype.card (TreeInput T 0) : ℝ) * (Fintype.card (TreeInput T 1) : ℝ)) := by
            simp only [ProbDist.map]
            rw [Finset.sum_eq_single (x, xy0.2)]
            · have hpair : ((x, xy0.2), W (x, xy0.2)) = ((x, xy0.2), w) := Prod.ext rfl ((hW_iff_A x).mpr hx)
              rw [if_pos hpair]
              simp [treeLaw, ProbDist.prod, ProbDist.uniform]; ring
            · intro xy' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hnum]
          have hdenom_ne : ((Fintype.card (TreeInput T 0) : ℝ) * (Fintype.card (TreeInput T 1) : ℝ)) ≠ 0 := by
            positivity
          field_simp [hdenom_ne, hcard_pos.ne']
        · rw [if_neg hx]
          by_contra hnz
          have hpos : Qw.pmf (x, xy0.2) > 0 := lt_of_le_of_ne (Qw.nonneg _) (Ne.symm hnz)
          exact hx ((hW_iff_A x).mp (hQw_supp (x, xy0.2) hpos))
      · intro x' _ hne; exact Finset.sum_eq_zero fun y' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Step D: Therefore `shannonEntropy (Qw.map Xsub) = |sub(v, b)| - subtreeDeficitX s m0 b tStar v π`!
    have hH_Xsub_eq : shannonEntropy (Qw.map Xsub) =
        ((childSubtreeNodes T 0 m0.1 v b).card : ℝ) - subtreeDeficitX s m0.1 b tStar.val v π := by
      have hcd := condDist_treeLaw_fst s m0.1.val m0.1.isLt.le tStar.val v π A B hA_ne hB_ne
        (fun x y => hrect x y) (fun x : TreeInput T 0 => fun u : childSubtreeNodes T 0 m0.1 v b => x.labels u.1)
      have hmap_eq : Qw.map Xsub = (uniformOn A hA_ne).map (fun x : TreeInput T 0 => fun u : childSubtreeNodes T 0 m0.1 v b => x.labels u.1) := by
        rw [← hQw_fst, probDist_map_map]; rfl
      rw [hmap_eq, ← hcd]
      unfold subtreeDeficitX; dsimp only; ring
    -- Step E: Similarly, for each `u ∈ Bool`, conditioning `Qw` on `U xy = u` fixes `transcriptBefore s (tStar + 1) xy = π_u`,
    -- so `condEntropy (Qw.map (Xsub, U)) = |sub(v, b)| - E_{Qw}[subtreeDeficitX s m0 b (tStar + 1) v (transcriptBefore s (tStar + 1) xy)]`!
    -- Indeed: since `e tStar = false` and `strat.schedule tStar = false`, `U xy` is Alice's bit at `tStar`,
    -- which is a function of `(xy.1, π)` alone! And `transcriptBefore s (tStar + 1) xy` is uniquely determined by `(π, U xy)`!
    have hH_Xsub_U_eq : condEntropy (Qw.map fun xy => (Xsub xy, U xy)) =
        ((childSubtreeNodes T 0 m0.1 v b).card : ℝ) -
        distExpect Qw (fun xy => subtreeDeficitX s m0.1 b (tStar.val + 1) v (transcriptBefore s (tStar.val + 1) xy)) := by
      -- For each `u : Bool`, define `π_u : DeliveredBefore e (tStar + 1) → Bool` extending `π` by `u` at `tStar`!
      let π_ext (u : Bool) : DeliveredBefore e (tStar.val + 1) → Bool := fun d =>
        if hlt : d.1.1.val < tStar.val then π ⟨d.1, hlt⟩ else u
      have htr_ext : ∀ xy, Qw.pmf xy > 0 → transcriptBefore s (tStar.val + 1) xy = π_ext (U xy) := by
        intro xy hpos; funext d; dsimp only [π_ext]
        by_cases hlt : d.1.1.val < tStar.val
        · rw [dif_pos hlt]; exact congrFun (hvbπ xy hpos).2.2.1 ⟨d.1, hlt⟩
        · rw [dif_neg hlt]
          have hge : tStar.val ≤ d.1.1.val := Nat.le_of_not_lt hlt
          have hlt1 : d.1.1.val < tStar.val + 1 := d.2
          have hd_eq : d.1 = ⟨tStar, he⟩ := Subtype.ext (Fin.ext (by change d.1.1.val = tStar.val; omega))
          show s.transcript xy.1 xy.2 d.1 = s.transcript xy.1 xy.2 ⟨tStar, he⟩
          rw [hd_eq]
      rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
      unfold distExpect
      have hconst_card : ((childSubtreeNodes T 0 m0.1 v b).card : ℝ) =
          ∑ xy, Qw.pmf xy * ((childSubtreeNodes T 0 m0.1 v b).card : ℝ) := by
        rw [← Finset.sum_mul, Qw.sum_one, one_mul]
      rw [hconst_card, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro xy _
      rcases (Qw.nonneg xy).eq_or_lt with h0 | hpos
      · simp [← h0]
      rw [← mul_sub]
      apply congrArg (Qw.pmf xy * ·)
      dsimp only
      have hπ1 := htr_ext xy hpos
      rw [hπ1]
      -- Show `condDist (Qw.map (Xsub, U)) (U xy) = condDist ((treeLaw T).map (Xsub, (V_{m0-1}, \Pi_{< tStar+1}))) (v, π_ext (U xy))`!
      obtain ⟨A1, B1, hrect1⟩ := simultaneous_prefix_finset_rectangle s m0.1.isLt.le v (π_ext (U xy))
      have hxy_in1 : xy.1 ∈ A1 ∧ xy.2 ∈ B1 := (hrect1 xy.1 xy.2).mp (Prod.ext (hvbπ xy hpos).1 hπ1)
      have hA1_ne : A1.Nonempty := ⟨xy.1, hxy_in1.1⟩
      have hB1_ne : B1.Nonempty := ⟨xy.2, hxy_in1.2⟩
      have hcd1 := condDist_treeLaw_fst s m0.1.val m0.1.isLt.le (tStar.val + 1) v (π_ext (U xy)) A1 B1 hA1_ne hB1_ne
        (fun x y => hrect1 x y) (fun x : TreeInput T 0 => fun u : childSubtreeNodes T 0 m0.1 v b => x.labels u.1)
      have hcd_eq : condDist (Qw.map fun xy' => (Xsub xy', U xy')) (U xy) =
          (uniformOn A1 hA1_ne).map (fun x : TreeInput T 0 => fun u : childSubtreeNodes T 0 m0.1 v b => x.labels u.1) := by
        -- Show `A1 = {x ∈ A | U (x, xy0.2) = U xy}`!
        have hA1_eq : ∀ x : TreeInput T 0, x ∈ A1 ↔ x ∈ A ∧ U (x, xy0.2) = U xy := by
          intro x; constructor
          · intro hx1
            have hy0_B1 : xy0.2 ∈ B1 := (hvbπ xy hpos).2.2.2 ▸ hxy_in1.2
            have hvp1 := (hrect1 x xy0.2).mpr ⟨hx1, hy0_B1⟩
            have hvx : (treeProtocol T).prefix x xy0.2 m0.1.val m0.1.isLt.le = v := congrArg Prod.fst hvp1
            have htr1 : transcriptBefore s (tStar.val + 1) (x, xy0.2) = π_ext (U xy) := congrArg Prod.snd hvp1
            have htr0 : transcriptBefore s tStar.val (x, xy0.2) = π := by
              funext d
              have h := congrFun htr1 ⟨d.1, Nat.lt_succ_of_lt d.2⟩
              dsimp only [π_ext] at h
              rw [dif_pos d.2] at h
              exact h
            have hxA : x ∈ A := ((hrect x xy0.2).mp (Prod.ext hvx htr0)).1
            have hUx : U (x, xy0.2) = U xy := by
              have := congrFun htr1 ⟨⟨tStar, he⟩, Nat.lt_succ_self tStar.val⟩
              simpa [π_ext, U, transcriptBefore] using this
            exact ⟨hxA, hUx⟩
          · rintro ⟨hxA, hUx⟩
            have hvp0 := (hrect x xy0.2).mpr ⟨hxA, hxy0_in.2⟩
            have hvx : (treeProtocol T).prefix x xy0.2 m0.1.val m0.1.isLt.le = v := congrArg Prod.fst hvp0
            have htr0 : transcriptBefore s tStar.val (x, xy0.2) = π := congrArg Prod.snd hvp0
            have htr1 : transcriptBefore s (tStar.val + 1) (x, xy0.2) = π_ext (U xy) := by
              funext d; dsimp only [π_ext]
              by_cases hlt : d.1.1.val < tStar.val
              · rw [dif_pos hlt]; exact congrFun htr0 ⟨d.1, hlt⟩
              · rw [dif_neg hlt]
                have hge : tStar.val ≤ d.1.1.val := Nat.le_of_not_lt hlt
                have hlt1 : d.1.1.val < tStar.val + 1 := d.2
                have hd_eq : d.1 = ⟨tStar, he⟩ := Subtype.ext (Fin.ext (by change d.1.1.val = tStar.val; omega))
                show s.transcript x xy0.2 d.1 = U xy
                rw [hd_eq]; exact hUx
            exact ((hrect1 x xy0.2).mp (Prod.ext hvx htr1)).1
        -- Both sides push forward `uniformOn A1` by `Xsub`!
        have hposU : 0 < (Qw.map fun xy' => (Xsub xy', U xy')).snd.pmf (U xy) := by
          rw [probDist_map_snd]; simp only [ProbDist.map]
          have hle := Finset.single_le_sum
            (f := fun xy' => if U xy' = U xy then Qw.pmf xy' else 0)
            (fun xy' _ => by split_ifs; exact Qw.nonneg _; exact le_rfl) (Finset.mem_univ xy)
          simp only [↓reduceIte] at hle; exact lt_of_lt_of_le hpos (by convert hle)
        -- Compute `(Qw.map (Xsub, U)).pmf (lbl, U xy)` and `.snd.pmf (U xy)` via `hQw_fst`:
        have hQw_pmf : ∀ x : TreeInput T 0, Qw.pmf (x, xy0.2) = (uniformOn A hA_ne).pmf x := by
          intro x; rw [← hQw_fst]; simp only [ProbDist.map]; rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single xy0.2]; · simp
            · intro y' _ hne; simp only [↓reduceIte]
              by_contra hnz; exact hne (hvbπ (x, y') (lt_of_le_of_ne (Qw.nonneg _) (Ne.symm hnz))).2.2.2
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hne; exact Finset.sum_eq_zero fun y' _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hden : (Qw.map fun xy' => (Xsub xy', U xy')).snd.pmf (U xy) = (A1.card : ℝ) / (A.card : ℝ) := by
          rw [probDist_map_snd]; simp only [ProbDist.map]; rw [Fintype.sum_prod_type]
          have hy : ∀ x : TreeInput T 0,
              (∑ y : TreeInput T 1, if U (x, y) = U xy then Qw.pmf (x, y) else 0) =
              if x ∈ A1 then (1 : ℝ) / (A.card : ℝ) else 0 := by
            intro x; rw [Finset.sum_eq_single xy0.2]
            · rw [hQw_pmf x]; unfold uniformOn; dsimp only
              by_cases hx1 : x ∈ A1
              · have ⟨hxA, hUx⟩ := (hA1_eq x).mp hx1
                rw [if_pos hUx, if_pos hxA, if_pos hx1]
              · rw [if_neg hx1]
                by_cases hUx : U (x, xy0.2) = U xy
                · have hxA : x ∉ A := fun h => hx1 ((hA1_eq x).mpr ⟨h, hUx⟩)
                  rw [if_pos hUx, if_neg hxA]
                · rw [if_neg hUx]
            · intro y' _ hne
              by_cases hU : U (x, y') = U xy
              · rw [if_pos hU]; by_contra hnz
                exact hne (hvbπ (x, y') (lt_of_le_of_ne (Qw.nonneg _) (Ne.symm hnz))).2.2.2
              · rw [if_neg hU]
            · intro h; exact absurd (Finset.mem_univ _) h
          trans (∑ x : TreeInput T 0, if x ∈ A1 then (1 : ℝ) / (A.card : ℝ) else 0)
          · exact Finset.sum_congr rfl fun x _ => by convert hy x
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        apply probDist_eq_of_pmf'; intro lbl
        rw [condDist_pmf _ hposU, hden]
        have hnum : (Qw.map fun xy' => (Xsub xy', U xy')).pmf (lbl, U xy) =
            ((uniformOn A1 hA1_ne).map (fun x : TreeInput T 0 => fun u : childSubtreeNodes T 0 m0.1 v b => x.labels u.1)).pmf lbl *
            ((A1.card : ℝ) / (A.card : ℝ)) := by
          simp only [ProbDist.map, uniformOn, Finset.sum_mul]; rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_eq_single xy0.2]
          · rw [hQw_pmf x]; unfold uniformOn; dsimp only
            have hA1_ne0 : (A1.card : ℝ) ≠ 0 := by exact_mod_cast hA1_ne.card_pos.ne'
            have hA_ne0 : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA_ne.card_pos.ne'
            by_cases hx1 : x ∈ A1
            · have ⟨hxA, hUx⟩ := (hA1_eq x).mp hx1
              by_cases hlbl : (fun u : childSubtreeNodes T 0 m0.1 v b => x.labels u.1) = lbl
              · have hpair : (Xsub (x, xy0.2), U (x, xy0.2)) = (lbl, U xy) := Prod.ext hlbl hUx
                rw [if_pos hpair, if_pos hxA, if_pos hlbl, if_pos hx1]; field_simp [hA1_ne0, hA_ne0]
              · have hpair : (Xsub (x, xy0.2), U (x, xy0.2)) ≠ (lbl, U xy) := fun h => hlbl (congrArg Prod.fst h)
                rw [if_neg hpair, if_neg hlbl, zero_mul]
            · rw [if_neg hx1, ite_self, zero_mul]
              by_cases hpair : (Xsub (x, xy0.2), U (x, xy0.2)) = (lbl, U xy)
              · have hUx : U (x, xy0.2) = U xy := congrArg Prod.snd hpair
                have hxA : x ∉ A := fun h => hx1 ((hA1_eq x).mpr ⟨h, hUx⟩)
                rw [if_pos hpair, if_neg hxA]
              · rw [if_neg hpair]
          · intro y' _ hne
            by_cases hpair : (Xsub (x, y'), U (x, y')) = (lbl, U xy)
            · rw [if_pos hpair]; by_contra hnz
              exact hne (hvbπ (x, y') (lt_of_le_of_ne (Qw.nonneg _) (Ne.symm hnz))).2.2.2
            · rw [if_neg hpair]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdiv_pos : (0 : ℝ) < (A1.card : ℝ) / (A.card : ℝ) :=
          div_pos (by exact_mod_cast hA1_ne.card_pos) (by exact_mod_cast hA_ne.card_pos)
        rw [hnum, mul_div_cancel_right₀ _ hdiv_pos.ne']
      rw [hcd_eq, ← hcd1]; unfold subtreeDeficitX; dsimp only; ring
    -- Step F: Replace `v`, `b` back with `xy`'s `(prefix, transcript)` inside `distExpect Qw`!
    have hrhs_rew : distExpect Qw (fun xy =>
          subtreeDeficitX s m0.1 ((treeProtocol T).transcript xy.1 xy.2 m0.1) (tStar.val + 1)
            ((treeProtocol T).prefix xy.1 xy.2 m0.1.val m0.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
          subtreeDeficitX s m0.1 ((treeProtocol T).transcript xy.1 xy.2 m0.1) tStar.val
            ((treeProtocol T).prefix xy.1 xy.2 m0.1.val m0.1.isLt.le) (transcriptBefore s tStar.val xy)) =
        distExpect Qw (fun xy => subtreeDeficitX s m0.1 b (tStar.val + 1) v (transcriptBefore s (tStar.val + 1) xy)) -
        subtreeDeficitX s m0.1 b tStar.val v π := by
      have h1 : distExpect Qw (fun xy =>
          subtreeDeficitX s m0.1 ((treeProtocol T).transcript xy.1 xy.2 m0.1) (tStar.val + 1)
            ((treeProtocol T).prefix xy.1 xy.2 m0.1.val m0.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
          subtreeDeficitX s m0.1 ((treeProtocol T).transcript xy.1 xy.2 m0.1) tStar.val
            ((treeProtocol T).prefix xy.1 xy.2 m0.1.val m0.1.isLt.le) (transcriptBefore s tStar.val xy)) =
          distExpect Qw (fun xy =>
            subtreeDeficitX s m0.1 b (tStar.val + 1) v (transcriptBefore s (tStar.val + 1) xy) -
            subtreeDeficitX s m0.1 b tStar.val v π) := by
        unfold distExpect; apply Finset.sum_congr rfl; intro xy _
        rcases (Qw.nonneg xy).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have h := hvbπ xy hpos; dsimp only; rw [h.1, h.2.1, h.2.2.1]
      rw [h1, distExpect_sub, distExpect_const]
    rw [hrhs_rew]
    linarith [hH_Xsub_le_P, hmi_symm, hH_Xsub_eq, hH_Xsub_U_eq]
  · -- `(cutStopLen strat e tStar xy0).val = T / 2`: `(P_odd, Y)` determines the ENTIRE path `P` on `Qw`, so LHS = 0 = RHS!
    have hstopT : (cutStopLen strat e tStar xy0).val = T / 2 := by
      have hle : (cutStopLen strat e tStar xy0).val ≤ T / 2 := Nat.le_of_lt_succ (cutStopLen strat e tStar xy0).isLt
      omega
    have hP_const : ∀ xy, Qw.pmf xy > 0 →
        (treeProtocol T).transcript xy.1 xy.2 = (treeProtocol T).transcript xy0.1 xy0.2 := by
      intro xy hpos
      have hW := (hQw_supp xy hpos).trans hxy0.symm
      have hdet := prefix_determined_by_stoppedAlice_Y hTev strat e tStar xy xy0
        (congrArg (fun q => q.2.1) hW) (congrArg Prod.fst hW)
      funext k; exact hdet.2.2 k (by
        rw [hdet.1, hstopT]; obtain ⟨m, rfl⟩ := hTev; have := k.isLt; omega)
    have h12 : condEntropy (Qw.map fun xy => (U xy, ())) =
        condEntropy (Qw.map fun xy => (U xy, (treeProtocol T).transcript xy.1 xy.2)) := by
      have hle1 := condEntropy_map_snd_le (Qw.map fun xy => (U xy, (treeProtocol T).transcript xy.1 xy.2)) (fun _ => ())
      have hle2 := condEntropy_map_snd_le (Qw.map fun xy => (U xy, ())) (fun _ => (treeProtocol T).transcript xy0.1 xy0.2)
      rw [probDist_map_map] at hle1 hle2
      have hcomp2 : (Qw.map ((fun p : Bool × Unit => (p.1, (treeProtocol T).transcript xy0.1 xy0.2)) ∘ fun xy => (U xy, ()))) =
          (Qw.map fun xy => (U xy, (treeProtocol T).transcript xy.1 xy.2)) := by
        apply probDist_eq_of_pmf'; intro q; simp only [ProbDist.map, Function.comp_def]
        apply Finset.sum_congr rfl; intro xy _
        rcases (Qw.nonneg xy).eq_or_lt with h0 | hpos
        · simp [← h0]
        · by_cases hq : (U xy, (treeProtocol T).transcript xy0.1 xy0.2) = q <;> simp [hP_const xy hpos, hq]
      rw [hcomp2] at hle2
      exact le_antisymm hle2 hle1
    have hrhs0 : ∑ m : {m : Fin T // m.val % 2 = 1},
        distExpect Qw (fun xy =>
          if (cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val then
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (tStar.val + 1)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) tStar.val
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s tStar.val xy)
          else 0) = 0 := by
      apply Finset.sum_eq_zero; intro m _
      unfold distExpect; apply Finset.sum_eq_zero; intro xy _
      rcases (Qw.nonneg xy).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hW := (hQw_supp xy hpos).trans hxy0.symm
        have hlen := (prefix_determined_by_stoppedAlice_Y hTev strat e tStar xy xy0
          (congrArg (fun q => q.2.1) hW) (congrArg Prod.fst hW)).1
        have hnot : ¬ ((cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val) := by
          rintro ⟨hlt, _⟩; rw [hlen, hstopT] at hlt; exact lt_irrefl _ hlt
        dsimp only; rw [if_neg hnot, mul_zero]
    rw [h12, sub_self, hrhs0]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
