import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsBobDrop

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Theorem 3, Step 3b: Old-Bits Bound, Half-Block Shift, and World-1 Bob Drop Lower Bound (`main.tex` lines 522–526) -/

/-- Supermartingale property of `bitCondEntropy` over any `[u, v]` (`u ≤ v`) on any
`(V_{< k}, Π_{< u})`-measurable event `E`. -/
theorem bitCondEntropy_supermartingale_interval {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (u v : ℕ) (huv : u ≤ v)
    (E : (Fin k.val → Bool) → (DeliveredBefore mask u → Bool) → Prop) :
    0 ≤ distExpect (treeLaw T) (fun xy =>
      if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) then
        bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) -
        bitCondEntropy s k v ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s v xy)
      else 0) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero =>
    have h0 : (fun xy =>
        if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) then
          bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) -
          bitCondEntropy s k (u + 0) ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (u + 0) xy)
        else 0) = fun _ => 0 := by funext xy; simp
    rw [h0, distExpect_const]
  | succ d ih =>
    have hstep : 0 ≤ distExpect (treeLaw T) (fun xy =>
        if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) then
          deltaBit s k (u + d) xy
        else 0) := by
      let G : (TreeInput T 0 × TreeInput T 1) → (Fin k.val → Bool) × (DeliveredBefore mask (u + d) → Bool) :=
        fun xy => ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s (u + d) xy)
      rw [treeLaw_total_expect G]
      apply Finset.sum_nonneg; intro vπ _
      by_cases hpos : 0 < ((treeLaw T).map G).pmf vπ
      · apply mul_nonneg (ProbDist.nonneg _ _)
        let restr : (DeliveredBefore mask (u + d) → Bool) → (DeliveredBefore mask u → Bool) :=
          fun π d0 => π ⟨d0.1, Nat.lt_of_lt_of_le d0.2 (Nat.le_add_right u d)⟩
        have hconst : ∀ xy, G xy = vπ →
            (if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) then deltaBit s k (u + d) xy else 0) =
            (if E vπ.1 (restr vπ.2) then deltaBit s k (u + d) xy else 0) := by
          intro xy hG; have hv : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = vπ.1 := congrArg Prod.fst hG
          have hπ : transcriptBefore s u xy = restr vπ.2 := by
            funext d0; exact congrFun (congrArg Prod.snd hG) ⟨d0.1, Nat.lt_of_lt_of_le d0.2 (Nat.le_add_right u d)⟩
          rw [hv, hπ]
        have hcd_eq : distExpect (condDist ((treeLaw T).map fun xy => (xy, G xy)) vπ)
              (fun xy => if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) then deltaBit s k (u + d) xy else 0) =
            distExpect (condDist ((treeLaw T).map fun xy => (xy, G xy)) vπ)
              (fun xy => if E vπ.1 (restr vπ.2) then deltaBit s k (u + d) xy else 0) := by
          unfold distExpect; apply Finset.sum_congr rfl; intro xy _
          by_cases h0 : (condDist ((treeLaw T).map fun xy' => (xy', G xy')) vπ).pmf xy = 0
          · simp [h0]
          · dsimp only; rw [hconst xy (condDist_treeLaw_support G vπ hpos xy h0)]
        rw [hcd_eq]
        by_cases hE : E vπ.1 (restr vπ.2)
        · simp only [hE, ↓reduceIte]
          exact deltaBit_expect_nonneg_on_fiber s k (u + d) vπ.1 vπ.2 hpos
        · simp only [hE, ↓reduceIte]; rw [distExpect_const]
      · have h0 : ((treeLaw T).map G).pmf vπ = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
        rw [h0, zero_mul]
    have hadd : distExpect (treeLaw T) (fun xy =>
          if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) then
            bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) -
            bitCondEntropy s k (u + (d + 1)) ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (u + (d + 1)) xy)
          else 0) =
        distExpect (treeLaw T) (fun xy =>
          if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) then
            bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) -
            bitCondEntropy s k (u + d) ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (u + d) xy)
          else 0) +
        distExpect (treeLaw T) (fun xy =>
          if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) then
            deltaBit s k (u + d) xy
          else 0) := by
      rw [← distExpect_add]; congr 1; funext xy; unfold deltaBit
      rw [show u + (d + 1) = u + d + 1 by omega]; split_ifs <;> ring
    rw [hadd]; exact add_nonneg (ih (Nat.le_add_right u d)) hstep
theorem hitLowSlot_eq_of_prefix_transcript {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (u : ℕ) (hu : u ≤ N) (xy1 xy2 : TreeInput T 0 × TreeInput T 1)
    (hv : (treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le = (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le)
    (hπ : transcriptBefore s u xy1 = transcriptBefore s u xy2) :
    hitLowSlot s k xy1 = u ↔ hitLowSlot s k xy2 = u := by
  have hbit : ∀ w ≤ u,
      bitCondEntropy s k w ((treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le) (transcriptBefore s w xy1) =
      bitCondEntropy s k w ((treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le) (transcriptBefore s w xy2) := by
    intro w hw; rw [hv]; congr 1; funext d; exact congrFun hπ ⟨d.1, Nat.lt_of_lt_of_le d.2 hw⟩
  have hiff : ∀ xy, hitLowSlot s k xy = u ↔
      (bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) ≤ theta0 ∧
       ∀ w < u, theta0 < bitCondEntropy s k w ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s w xy)) := by
    intro xy; unfold hitLowSlot; dsimp only; split_ifs with hne
    · constructor
      · intro heq
        have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        rw [heq] at hmem
        refine ⟨hmem, fun w hw => ?_⟩
        by_contra hle; push Not at hle
        have hmem_w : w ∈ (Finset.range (N + 1)).filter (fun t =>
            bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy) ≤ theta0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
        have hmin := Finset.min'_le _ w hmem_w
        omega
      · rintro ⟨hle, hlt⟩
        have hmem_u : u ∈ (Finset.range (N + 1)).filter (fun t =>
            bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy) ≤ theta0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
        have hle1 : Finset.min' _ hne ≤ u := Finset.min'_le _ u hmem_u
        have hle2 : u ≤ Finset.min' _ hne := by
          by_contra hgt; push Not at hgt
          have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          linarith [hlt _ hgt]
        omega
    · constructor
      · intro heq; omega
      · rintro ⟨hle, _⟩; exact (hne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩⟩).elim
  rw [hiff, hiff, hbit u le_rfl]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun w hw => by rw [← hbit w hw.le]; exact h2 w hw⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun w hw => by rw [hbit w hw.le]; exact h2 w hw⟩⟩

set_option maxHeartbeats 600000 in
/-- **Old-bits drop bound for a fixed erasure mask `e` (`main.tex` line 522):**
For any `R' : Finset (Fin K)` of disjoint blocks and any choice of `tStarOf r ∈ firstHalfAlice r`,
summing the drop of old Bob bits (`k < cutIdx strat e (tStarOf r) xy`) across `r ∈ R'` is at most `theta0 * (T / 2)`. -/
theorem old_bits_drop_sum_fixed_le {T N : ℕ} (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hK : off + 2 * L * K ≤ N) (e : Fin N → Bool)
    (R' : Finset (Fin K)) (tStarOf : Fin K → Fin N)
    (htStar : ∀ r ∈ R', (tStarOf r).val < blockStart off L r.val + L) :
    ∑ r ∈ R',
      distExpect (treeLaw T) (fun xy =>
        ∑ k : Fin T, if k.val < cutIdx strat e (tStarOf r) xy ∧ k.val % 2 = 1 then
          bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) -
          bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + 2 * L)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy)
        else 0) ≤
    theta0 * ((T : ℝ) / 2) := by
  set s := strat.noiseless e
  -- Swap `∑ r ∈ R'` and `∑ k : Fin T`:
  have hswap : (∑ r ∈ R', distExpect (treeLaw T) (fun xy =>
        ∑ k : Fin T, if k.val < cutIdx strat e (tStarOf r) xy ∧ k.val % 2 = 1 then
          bitCondEntropy s k (blockStart off L r.val + L)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
          bitCondEntropy s k (blockStart off L r.val + 2 * L)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
        else 0)) =
      ∑ k : Fin T, if k.val % 2 = 1 then
        ∑ r ∈ R', distExpect (treeLaw T) (fun xy =>
          if k.val < cutIdx strat e (tStarOf r) xy then
            bitCondEntropy s k (blockStart off L r.val + L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
            bitCondEntropy s k (blockStart off L r.val + 2 * L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
          else 0)
      else 0 := by
    trans (∑ r ∈ R', ∑ k : Fin T, if k.val % 2 = 1 then
        distExpect (treeLaw T) (fun xy =>
          if k.val < cutIdx strat e (tStarOf r) xy then
            bitCondEntropy s k (blockStart off L r.val + L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
            bitCondEntropy s k (blockStart off L r.val + 2 * L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
          else 0)
      else 0)
    · apply Finset.sum_congr rfl; intro r _
      rw [distExpect_sum]; apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val % 2 = 1
      · simp only [hk, and_true, ↓reduceIte]
      · simp only [hk, and_false, ↓reduceIte]; exact distExpect_const _ 0
    · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
      split_ifs <;> simp
  rw [hswap]
  -- Bound each odd `k` by `theta0`!
  have hper_k : ∀ k : Fin T, k.val % 2 = 1 →
      ∑ r ∈ R', distExpect (treeLaw T) (fun xy =>
        if k.val < cutIdx strat e (tStarOf r) xy then
          bitCondEntropy s k (blockStart off L r.val + L)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
          bitCondEntropy s k (blockStart off L r.val + 2 * L)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
        else 0) ≤ theta0 := by
    intro k hk
    -- Step 1: For each `r ∈ R'`, `k.val < cutIdx strat e (tStarOf r) xy` implies `hitLowSlot s k xy ≤ blockStart off L r.val + L`,
    -- and both events are `(prefix k, transcriptBefore s c_r)`-measurable, so by supermartingale we can relax to `hitLowSlot ≤ c_r`!
    have hrelax : ∀ r ∈ R',
        distExpect (treeLaw T) (fun xy =>
          if k.val < cutIdx strat e (tStarOf r) xy then
            bitCondEntropy s k (blockStart off L r.val + L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
            bitCondEntropy s k (blockStart off L r.val + 2 * L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
          else 0) ≤
        distExpect (treeLaw T) (fun xy =>
          if hitLowSlot s k xy ≤ blockStart off L r.val + L then
            bitCondEntropy s k (blockStart off L r.val + L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
            bitCondEntropy s k (blockStart off L r.val + 2 * L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
          else 0) := by
      intro r hr
      have hc_le : blockStart off L r.val + L ≤ N := by
        unfold blockStart; have := r.isLt
        calc off + 2 * L * r.val + L ≤ off + 2 * L * r.val + 2 * L := by omega
          _ = off + 2 * L * (r.val + 1) := by ring
          _ ≤ off + 2 * L * K := Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
          _ ≤ N := hK
      -- `k.val < cutIdx strat e (tStarOf r) xy` implies `hitLowSlot s k xy ≤ (tStarOf r).val < c_r`!
      have himp : ∀ xy, k.val < cutIdx strat e (tStarOf r) xy → hitLowSlot s k xy ≤ blockStart off L r.val + L := by
        intro xy hlt
        have hle_ts : hitLowSlot s k xy ≤ (tStarOf r).val := by
          by_contra hgt; push Not at hgt
          unfold cutIdx at hlt; dsimp only at hlt
          set S := Finset.univ.filter fun m : Fin T => m.val % 2 = 1 ∧ (tStarOf r).val < hitLowSlot s m xy
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hgt⟩
          have hne : S.Nonempty := ⟨k, hkS⟩
          rw [dite_eq_left hne] at hlt
          have hmin := Finset.min'_le S k hkS
          omega
        exact le_trans hle_ts (htStar r hr).le
      -- Apply `bitCondEntropy_supermartingale_interval` to the difference event `E_diff`:
      let E_diff : (Fin k.val → Bool) → (DeliveredBefore e (blockStart off L r.val + L) → Bool) → Prop :=
        fun vk π => ∃ xy, (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = vk ∧
          transcriptBefore s (blockStart off L r.val + L) xy = π ∧
          hitLowSlot s k xy ≤ blockStart off L r.val + L ∧ ¬ k.val < cutIdx strat e (tStarOf r) xy
      have hEdiff_iff : ∀ xy,
          E_diff ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) ↔
          (hitLowSlot s k xy ≤ blockStart off L r.val + L ∧ ¬ k.val < cutIdx strat e (tStarOf r) xy) := by
        intro xy; constructor
        · rintro ⟨xy', hv', hπ', hhit', hnot'⟩
          have hhit : hitLowSlot s k xy ≤ blockStart off L r.val + L := by
            have hu : hitLowSlot s k xy' ≤ N := le_trans hhit' hc_le
            have hπu : transcriptBefore s (hitLowSlot s k xy') xy' = transcriptBefore s (hitLowSlot s k xy') xy := by
              funext d; exact congrFun hπ' ⟨d.1, Nat.lt_of_lt_of_le d.2 hhit'⟩
            have heq := (hitLowSlot_eq_of_prefix_transcript s k (hitLowSlot s k xy') hu xy' xy hv' hπu).mp rfl
            rw [heq]; exact hhit'
          have hnot : ¬ k.val < cutIdx strat e (tStarOf r) xy := by
            intro hlt; apply hnot'
            have hpref_eq : ∀ i : Fin T, i.val < k.val →
                (treeProtocol T).transcript xy.1 xy.2 i = (treeProtocol T).transcript xy'.1 xy'.2 i := by
              intro i hi
              have h1 := ((treeProtocol T).prefix_castLE xy.1 xy.2 k.isLt.le le_rfl ⟨i.val, hi⟩).symm
              have h2 := ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl ⟨i.val, hi⟩).symm
              exact h1.symm.trans ((congrFun hv'.symm ⟨i.val, hi⟩).trans h2)
            have htr_ts : transcriptBefore s (tStarOf r).val xy = transcriptBefore s (tStarOf r).val xy' := by
              funext d; exact congrFun hπ'.symm ⟨d.1, lt_trans d.2 (htStar r hr)⟩
            -- Direct proof of `k.val < cutIdx strat e (tStarOf r) xy'`:
            unfold cutIdx at hlt ⊢; dsimp only at hlt ⊢
            set S1 := Finset.univ.filter fun m : Fin T => m.val % 2 = 1 ∧ (tStarOf r).val < hitLowSlot s m xy
            set S2 := Finset.univ.filter fun m : Fin T => m.val % 2 = 1 ∧ (tStarOf r).val < hitLowSlot s m xy'
            split_ifs with hne2
            · -- `min' S2` has `m2.val ≤ k.val`? If so, `m2 ∈ S1`, contradiction with `k < min' S1`!
              by_contra hle2; push Not at hle2
              set m2 := S2.min' hne2
              have hm2 := Finset.mem_filter.mp (Finset.min'_mem S2 hne2)
              have hm2_le : m2.val ≤ k.val := hle2
              have hv_m2 : (treeProtocol T).prefix xy.1 xy.2 m2.val m2.isLt.le =
                           (treeProtocol T).prefix xy'.1 xy'.2 m2.val m2.isLt.le := by
                funext i
                have hi : i.val < k.val := lt_of_lt_of_le i.isLt hm2_le
                have h1 := ((treeProtocol T).prefix_castLE xy.1 xy.2 k.isLt.le le_rfl ⟨i.val, hi⟩).symm
                have h2 := ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl ⟨i.val, hi⟩).symm
                have h3 := (treeProtocol T).prefix_castLE xy.1 xy.2 m2.isLt.le le_rfl i
                have h4 := (treeProtocol T).prefix_castLE xy'.1 xy'.2 m2.isLt.le le_rfl i
                rw [← h3, ← h4]; exact h1.symm.trans ((congrFun hv'.symm ⟨i.val, hi⟩).trans h2)
              have hts_le : (tStarOf r).val ≤ N := (tStarOf r).isLt.le
              have hm2_in1 : m2 ∈ S1 := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2.2.1, ?_⟩
                rw [lt_hitLowSlot_iff _ _ _ hts_le]
                have h2 := (lt_hitLowSlot_iff s m2 xy' hts_le).mp hm2.2.2
                intro u hu
                have hπu : transcriptBefore s u xy = transcriptBefore s u xy' := by
                  funext d; exact congrFun htr_ts ⟨d.1, Nat.lt_of_lt_of_le d.2 hu⟩
                rw [hv_m2, hπu]; exact h2 u hu
              split_ifs at hlt with hne1
              · have hmin1 := Finset.min'_le S1 m2 hm2_in1; omega
              · exact hne1 ⟨m2, hm2_in1⟩
            · omega
          exact ⟨hhit, hnot⟩
        · rintro ⟨hhit, hnot⟩; exact ⟨xy, rfl, rfl, hhit, hnot⟩
      have hsup := bitCondEntropy_supermartingale_interval s k (blockStart off L r.val + L) (blockStart off L r.val + 2 * L)
        (by omega) E_diff
      have hdiff_eq : distExpect (treeLaw T) (fun xy =>
            if hitLowSlot s k xy ≤ blockStart off L r.val + L then
              bitCondEntropy s k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
              bitCondEntropy s k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
            else 0) -
          distExpect (treeLaw T) (fun xy =>
            if k.val < cutIdx strat e (tStarOf r) xy then
              bitCondEntropy s k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
              bitCondEntropy s k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
            else 0) =
          distExpect (treeLaw T) (fun xy =>
            if E_diff ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) then
              bitCondEntropy s k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
              bitCondEntropy s k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
            else 0) := by
        rw [← distExpect_sub]; congr 1; funext xy
        by_cases h1 : k.val < cutIdx strat e (tStarOf r) xy
        · have h2 := himp xy h1
          have h3 : ¬ E_diff ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) :=
            fun h => ((hEdiff_iff xy).mp h).2 h1
          rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right h3, sub_self]
        · by_cases h2 : hitLowSlot s k xy ≤ blockStart off L r.val + L
          · have h3 := (hEdiff_iff xy).mpr ⟨h2, h1⟩
            rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h3, sub_zero]
          · have h3 : ¬ E_diff ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) :=
              fun h => h2 ((hEdiff_iff xy).mp h).1
            rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h3, sub_zero]
      rw [← sub_nonneg, hdiff_eq]
      refine le_of_le_of_eq hsup (congrArg (distExpect (treeLaw T)) (funext fun xy => ?_))
      by_cases hE : E_diff ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) <;>
        simp only [hE, ↓reduceIte]
    have htel_all : ∑ r ∈ R', distExpect (treeLaw T) (fun xy =>
          if hitLowSlot s k xy ≤ blockStart off L r.val + L then
            bitCondEntropy s k (blockStart off L r.val + L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
            bitCondEntropy s k (blockStart off L r.val + 2 * L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
          else 0) ≤ theta0 := by
      -- For each `u ≤ N`, let `E_u` be `{hitLowSlot s k xy = u}` and telescope along `r ∈ Fin K` (`r.val = 0, 1, ..., K - 1`)!
      have hper_u : ∀ u ∈ Finset.range (N + 1),
          ∑ r ∈ R', distExpect (treeLaw T) (fun xy =>
            if hitLowSlot s k xy = u ∧ u ≤ blockStart off L r.val + L then
              bitCondEntropy s k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
              bitCondEntropy s k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
            else 0) ≤
          theta0 * distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u then (1 : ℝ) else 0) := by
        intro u hu
        have hu_le : u ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        let Eu : (Fin k.val → Bool) → (DeliveredBefore e u → Bool) → Prop :=
          fun vk π => ∃ xy, (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = vk ∧
            transcriptBefore s u xy = π ∧ hitLowSlot s k xy = u
        have hEu_iff : ∀ xy, Eu ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) ↔
            hitLowSlot s k xy = u := by
          intro xy; constructor
          · rintro ⟨xy', hv', hπ', heq'⟩
            exact (hitLowSlot_eq_of_prefix_transcript s k u hu_le xy' xy hv' hπ').mp heq'
          · intro heq; exact ⟨xy, rfl, rfl, heq⟩
        -- For any `a ≤ b` with `u ≤ a`, `E[1_{τ = u} * (H_k(a) - H_k(b))] ≥ 0`!
        have hsup_u : ∀ a b : ℕ, u ≤ a → a ≤ b →
            0 ≤ distExpect (treeLaw T) (fun xy =>
              if hitLowSlot s k xy = u then
                bitCondEntropy s k a ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s a xy) -
                bitCondEntropy s k b ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s b xy)
              else 0) := by
          intro a b hua hab
          let Ea : (Fin k.val → Bool) → (DeliveredBefore e a → Bool) → Prop :=
            fun vk π => Eu vk (fun d => π ⟨d.1, Nat.lt_of_lt_of_le d.2 hua⟩)
          have h := bitCondEntropy_supermartingale_interval s k a b hab Ea
          refine le_of_le_of_eq h (congrArg (distExpect (treeLaw T)) (funext fun xy => ?_))
          have htr : (fun d : DeliveredBefore e u => transcriptBefore s a xy ⟨d.1, Nat.lt_of_lt_of_le d.2 hua⟩) =
              transcriptBefore s u xy := rfl
          by_cases hE : hitLowSlot s k xy = u <;> simp only [Ea, htr, hEu_iff xy, hE, ↓reduceIte]
        -- Induct on `m ≤ K`: `∑ r ∈ R' with r < m, drop_u(r) + E[1_{τ = u} * H_k(max u (off + 2*L*m))] ≤ E[1_{τ = u} * H_k(u)]`!
        have hind : ∀ m ≤ K,
            (∑ r ∈ R'.filter (fun r => r.val < m), distExpect (treeLaw T) (fun xy =>
              if hitLowSlot s k xy = u ∧ u ≤ blockStart off L r.val + L then
                bitCondEntropy s k (blockStart off L r.val + L)
                  ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
                bitCondEntropy s k (blockStart off L r.val + 2 * L)
                  ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
              else 0)) +
            distExpect (treeLaw T) (fun xy =>
              if hitLowSlot s k xy = u then
                bitCondEntropy s k (max u (off + 2 * L * m))
                  ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * m)) xy)
              else 0) ≤
            distExpect (treeLaw T) (fun xy =>
              if hitLowSlot s k xy = u then
                bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy)
              else 0) := by
          intro m; induction m with
          | zero =>
            intro _; simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add]
            have h := hsup_u u (max u (off + 2 * L * 0)) le_rfl (le_max_left _ _)
            have hsub : distExpect (treeLaw T) (fun xy =>
                  if hitLowSlot s k xy = u then
                    bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) -
                    bitCondEntropy s k (max u (off + 2 * L * 0))
                      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * 0)) xy)
                  else 0) =
                distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u then
                  bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) else 0) -
                distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u then
                  bitCondEntropy s k (max u (off + 2 * L * 0))
                    ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * 0)) xy) else 0) := by
              rw [← distExpect_sub]; congr 1; funext xy; split_ifs <;> ring
            linarith
          | succ m ihm =>
            intro hmK
            have ih := ihm (Nat.le_of_succ_le hmK)
            set rm : Fin K := ⟨m, hmK⟩
            have hsplit_f : R'.filter (fun r => r.val < m + 1) =
                (if rm ∈ R' then insert rm (R'.filter (fun r => r.val < m)) else R'.filter (fun r => r.val < m)) := by
              ext r; split_ifs with hrm
              · simp only [Finset.mem_insert, Finset.mem_filter]
                constructor
                · rintro ⟨hr, hlt⟩; by_cases hEq : r.val = m
                  · left; exact Fin.ext hEq
                  · right; exact ⟨hr, by omega⟩
                · rintro (rfl | ⟨hr, hlt⟩)
                  · exact ⟨hrm, Nat.lt_succ_self m⟩
                  · exact ⟨hr, by omega⟩
              · simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hr, hlt⟩; refine ⟨hr, ?_⟩
                  by_contra hge
                  have hreq : rm = r := Fin.ext (by dsimp only [rm]; omega)
                  exact hrm (hreq ▸ hr)
                · rintro ⟨hr, hlt⟩; exact ⟨hr, by omega⟩
            have hnot_in : rm ∉ R'.filter (fun r => r.val < m) := by simp [rm]
            have hgap_all :
                (if rm ∈ R' then distExpect (treeLaw T) (fun xy =>
                  if hitLowSlot s k xy = u ∧ u ≤ blockStart off L m + L then
                    bitCondEntropy s k (blockStart off L m + L)
                      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L m + L) xy) -
                    bitCondEntropy s k (blockStart off L m + 2 * L)
                      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L m + 2 * L) xy)
                  else 0) else 0) +
                distExpect (treeLaw T) (fun xy =>
                  if hitLowSlot s k xy = u then
                    bitCondEntropy s k (max u (off + 2 * L * (m + 1)))
                      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * (m + 1))) xy)
                  else 0) ≤
                distExpect (treeLaw T) (fun xy =>
                  if hitLowSlot s k xy = u then
                    bitCondEntropy s k (max u (off + 2 * L * m))
                      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * m)) xy)
                  else 0) := by
              by_cases hcase : rm ∈ R' ∧ u ≤ blockStart off L m + L
              · rw [ite_eq_left hcase.1]
                have hm1 : max u (off + 2 * L * m) ≤ blockStart off L m + L := by
                  unfold blockStart; exact max_le hcase.2 (by omega)
                have hm2 : max u (off + 2 * L * (m + 1)) = blockStart off L m + 2 * L := by
                  unfold blockStart
                  have h2 := hcase.2; unfold blockStart at h2
                  have heq : off + 2 * L * (m + 1) = off + 2 * L * m + 2 * L := by ring
                  rw [heq]; exact max_eq_right (by omega)
                have hgap := hsup_u (max u (off + 2 * L * m)) (blockStart off L m + L) (le_max_left _ _) hm1
                have hcomb : distExpect (treeLaw T) (fun xy =>
                      if hitLowSlot s k xy = u then
                        bitCondEntropy s k (max u (off + 2 * L * m))
                          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * m)) xy) -
                        bitCondEntropy s k (blockStart off L m + L)
                          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L m + L) xy)
                      else 0) =
                    distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u then
                      bitCondEntropy s k (max u (off + 2 * L * m))
                        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * m)) xy) else 0) -
                    (distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u ∧ u ≤ blockStart off L m + L then
                      bitCondEntropy s k (blockStart off L m + L)
                        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L m + L) xy) -
                      bitCondEntropy s k (blockStart off L m + 2 * L)
                        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L m + 2 * L) xy) else 0) +
                     distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u then
                      bitCondEntropy s k (max u (off + 2 * L * (m + 1)))
                        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * (m + 1))) xy) else 0)) := by
                  rw [← distExpect_add, ← distExpect_sub]; congr 1; funext xy
                  rw [hm2]; by_cases hEq : hitLowSlot s k xy = u
                  · simp only [hEq, hcase.2, and_self, ↓reduceIte]; ring
                  · simp only [hEq, false_and, ↓reduceIte]; ring
                linarith
              · have hzero : (if rm ∈ R' then distExpect (treeLaw T) (fun xy =>
                    if hitLowSlot s k xy = u ∧ u ≤ blockStart off L m + L then
                      bitCondEntropy s k (blockStart off L m + L)
                        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L m + L) xy) -
                      bitCondEntropy s k (blockStart off L m + 2 * L)
                        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L m + 2 * L) xy)
                    else 0) else 0) = 0 := by
                  split_ifs with hrm
                  · have hnu : ¬ u ≤ blockStart off L m + L := fun h => hcase ⟨hrm, h⟩
                    simp only [hnu, and_false, ↓reduceIte]; exact distExpect_const _ 0
                  · rfl
                rw [hzero, zero_add]
                have hle_m : max u (off + 2 * L * m) ≤ max u (off + 2 * L * (m + 1)) :=
                  max_le_max_left u (by ring_nf; omega)
                have hgap := hsup_u (max u (off + 2 * L * m)) (max u (off + 2 * L * (m + 1))) (le_max_left _ _) hle_m
                have hsub : distExpect (treeLaw T) (fun xy =>
                      if hitLowSlot s k xy = u then
                        bitCondEntropy s k (max u (off + 2 * L * m))
                          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * m)) xy) -
                        bitCondEntropy s k (max u (off + 2 * L * (m + 1)))
                          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * (m + 1))) xy)
                      else 0) =
                    distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u then
                      bitCondEntropy s k (max u (off + 2 * L * m))
                        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * m)) xy) else 0) -
                    distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u then
                      bitCondEntropy s k (max u (off + 2 * L * (m + 1)))
                        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * (m + 1))) xy) else 0) := by
                  rw [← distExpect_sub]; congr 1; funext xy; split_ifs <;> ring
                linarith
            rw [hsplit_f]
            by_cases hrm : rm ∈ R'
            · rw [ite_eq_left hrm, Finset.sum_insert hnot_in]; rw [ite_eq_left hrm] at hgap_all; linarith
            · rw [ite_eq_right hrm]; rw [ite_eq_right hrm] at hgap_all; linarith
        have hK_res := hind K le_rfl
        have hfilt_all : R'.filter (fun r => r.val < K) = R' := by
          ext r; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact r.isLt
        rw [hfilt_all] at hK_res
        have htail_nn : 0 ≤ distExpect (treeLaw T) (fun xy =>
            if hitLowSlot s k xy = u then
              bitCondEntropy s k (max u (off + 2 * L * K))
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (max u (off + 2 * L * K)) xy)
            else 0) :=
          distExpect_nonneg _ fun xy => by split_ifs; exact bitCondEntropy_nonneg _ _ _ _ _; exact le_rfl
        -- On `hitLowSlot s k xy = u` (`u ≤ N`), `bitCondEntropy s k u ≤ theta0`!
        have htop_le : distExpect (treeLaw T) (fun xy =>
              if hitLowSlot s k xy = u then
                bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy)
              else 0) ≤
            theta0 * distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u then (1 : ℝ) else 0) := by
          rw [← distExpect_const_mul]; apply distExpect_mono; intro xy
          by_cases heq : hitLowSlot s k xy = u
          · rw [ite_eq_left heq, ite_eq_left heq, mul_one]
            unfold hitLowSlot at heq; dsimp only at heq; split_ifs at heq with hne
            · have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2; rwa [heq] at hmem
            · omega
          · rw [ite_eq_right heq, ite_eq_right heq, mul_zero]
        linarith
      -- Sum `hper_u` over `u ∈ Finset.range (N + 1)`!
      have hdecomp : ∑ r ∈ R', distExpect (treeLaw T) (fun xy =>
            if hitLowSlot s k xy ≤ blockStart off L r.val + L then
              bitCondEntropy s k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
              bitCondEntropy s k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
            else 0) =
          ∑ u ∈ Finset.range (N + 1), ∑ r ∈ R', distExpect (treeLaw T) (fun xy =>
            if hitLowSlot s k xy = u ∧ u ≤ blockStart off L r.val + L then
              bitCondEntropy s k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + L) xy) -
              bitCondEntropy s k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (blockStart off L r.val + 2 * L) xy)
            else 0) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
        rw [← distExpect_sum]; congr 1; funext xy
        have hc_le : blockStart off L r.val + L ≤ N := by
          unfold blockStart; have := r.isLt
          calc off + 2 * L * r.val + L ≤ off + 2 * L * r.val + 2 * L := by omega
            _ = off + 2 * L * (r.val + 1) := by ring
            _ ≤ off + 2 * L * K := Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
            _ ≤ N := hK
        by_cases hle : hitLowSlot s k xy ≤ blockStart off L r.val + L
        · rw [ite_eq_left hle, Finset.sum_eq_single (hitLowSlot s k xy)]
          · rw [ite_eq_left ⟨rfl, hle⟩]
          · intro u _ hne; exact ite_eq_right (fun h => hne h.1.symm)
          · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
        · rw [ite_eq_right hle]; symm; apply Finset.sum_eq_zero; intro u _
          exact ite_eq_right (fun h : hitLowSlot s k xy = u ∧ u ≤ blockStart off L r.val + L => hle (h.1 ▸ h.2))
      rw [hdecomp]
      calc ∑ u ∈ Finset.range (N + 1), _ ≤
            ∑ u ∈ Finset.range (N + 1), theta0 * distExpect (treeLaw T) (fun xy => if hitLowSlot s k xy = u then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hper_u
        _ = theta0 * distExpect (treeLaw T) (fun xy => ∑ u ∈ Finset.range (N + 1), if hitLowSlot s k xy = u then (1 : ℝ) else 0) := by
            rw [← Finset.mul_sum, distExpect_sum]
        _ ≤ theta0 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by unfold theta0; norm_num)
            refine (distExpect_mono _ fun xy => ?_).trans (distExpect_const _ 1).le
            by_cases hle : hitLowSlot s k xy < N + 1
            · rw [Finset.sum_eq_single (hitLowSlot s k xy)]
              · rw [ite_eq_left rfl]
              · intro u _ hne; exact ite_eq_right hne.symm
              · intro h; exact (h (Finset.mem_range.mpr hle)).elim
            · rw [Finset.sum_eq_zero]; · norm_num
              · intro u hu; exact ite_eq_right (fun heq : hitLowSlot s k xy = u => hle (heq ▸ Finset.mem_range.mp hu))
        _ = theta0 := mul_one _
    exact (Finset.sum_le_sum hrelax).trans htel_all
  -- Sum over all `T / 2` odd `k : Fin T`:
  calc ∑ k : Fin T, (if k.val % 2 = 1 then _ else 0) ≤
        ∑ k : Fin T, (if k.val % 2 = 1 then theta0 else 0) := by
        apply Finset.sum_le_sum; intro k _; split_ifs with hk; exact hper_k k hk; exact le_rfl
    _ = theta0 * ((T : ℝ) / 2) := by
        rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
        obtain ⟨m, rfl⟩ := hTev
        have hcard : (Finset.univ.filter (fun k : Fin (m + m) => k.val % 2 = 1)).card = m := by
          have eqv : {k : Fin (m + m) // k.val % 2 = 1} ≃ Fin m :=
            { toFun := fun k => ⟨k.1.val / 2, by have := k.1.isLt; omega⟩
              invFun := fun i => ⟨⟨2 * i.val + 1, by have := i.isLt; omega⟩, by dsimp; omega⟩
              left_inv := fun k => Subtype.ext (Fin.ext (by have := k.2; dsimp; omega))
              right_inv := fun i => Fin.ext (by dsimp; omega) }
          rw [← Fintype.card_coe]
          exact (Fintype.card_congr ((Equiv.subtypeEquivRight (by simp)).trans eqv)).trans (Fintype.card_fin m)
        rw [hcard]; push_cast; ring

/-- Chain rule for `H(P | X, Π_{< t}) = E[∑_{k odd} bitCondEntropy s k t (prefix k) (transcriptBefore s t)]`
for ANY `t : ℕ` (including `t = 0` and `t = N`). -/
theorem condEntropy_path_given_x_transcript {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (t : ℕ) :
    let s := strat.noiseless e
    condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s t xy))) =
    distExpect (treeLaw T) (fun xy =>
      ∑ k : Fin T, if k.val % 2 = 1 then
        bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)
      else 0) := by
  intro s
  rw [condEntropy_fin_chain_rule ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s t xy))), distExpect_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [probDist_map_map]
  let G : (TreeInput T 0 × TreeInput T 1) → (Fin k.val → Bool) × (TreeInput T 0 × (DeliveredBefore e t → Bool)) :=
    fun xy => ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, (xy.1, transcriptBefore s t xy))
  have hpref_eq : ∀ xy : TreeInput T 0 × TreeInput T 1, (fun i : Fin k.val => (treeProtocol T).transcript xy.1 xy.2 ⟨i.val, lt_trans i.isLt k.isLt⟩) =
      (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le := fun xy => by
    funext i; exact (treeProtocol T).prefix_castLE xy.1 xy.2 k.isLt.le le_rfl i
  have hG_map : condEntropy ((treeLaw T).map ((fun zb : (Fin T → Bool) × _ => (zb.1 k, (zb.2, fun j : Fin k.val => zb.1 ⟨j.val, lt_trans j.isLt k.isLt⟩))) ∘
        fun xy : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s t xy)))) =
      condEntropy ((treeLaw T).map fun xy : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).transcript xy.1 xy.2 k, G xy)) := by
    have hsw := condEntropy_map_equiv_snd ((treeLaw T).map fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).transcript xy.1 xy.2 k, ((xy.1, transcriptBefore s t xy), (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)))
      (Equiv.prodComm _ _)
    rw [probDist_map_map] at hsw
    trans (condEntropy ((treeLaw T).map fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).transcript xy.1 xy.2 k, ((xy.1, transcriptBefore s t xy), (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le))))
    · apply congrArg condEntropy; congr 1; funext xy; simp only [Function.comp_def, hpref_eq]
    · rw [← hsw]; apply congrArg condEntropy; congr 1
  rw [hG_map, condEntropy_eq_expect, distExpect_condDist_total (treeLaw T) G, probDist_map_snd]; unfold distExpect
  apply Finset.sum_congr rfl; intro g _
  by_cases hpos : 0 < ((treeLaw T).map G).pmf g
  · apply congrArg (((treeLaw T).map G).pmf g * ·)
    obtain ⟨xy0, hxy0⟩ : ∃ xy0, G xy0 = g := by
      by_contra hno; push Not at hno
      have h0 : ((treeLaw T).map G).pmf g = 0 := by
        simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy _; simp [hno xy]
      linarith
    set v := (treeProtocol T).prefix xy0.1 xy0.2 k.val k.isLt.le
    set x0 := xy0.1
    set π := transcriptBefore s t xy0
    have hsupp : ∀ xy, (condDist ((treeLaw T).map fun xy' => (xy', G xy')) g).pmf xy ≠ 0 → G xy = g := by
      intro xy hne; by_contra hng; apply hne
      rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos)]
      have hnum : ((treeLaw T).map fun xy' => (xy', G xy')).pmf (xy, g) = 0 := by
        simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy' _; split_ifs with h
        · exfalso; have h1 : xy' = xy := congrArg Prod.fst h; subst h1; exact hng (congrArg Prod.snd h)
        · rfl
      rw [hnum, zero_div]
    have hrhs : distExpect (condDist ((treeLaw T).map fun xy' => (xy', G xy')) g)
        (fun xy => if k.val % 2 = 1 then bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy) else 0) =
        (if k.val % 2 = 1 then bitCondEntropy s k t v π else 0) := by
      trans (distExpect (condDist ((treeLaw T).map fun xy' => (xy', G xy')) g)
        (fun _ => if k.val % 2 = 1 then bitCondEntropy s k t v π else 0))
      · unfold distExpect; apply Finset.sum_congr rfl; intro xy _
        by_cases h0 : (condDist ((treeLaw T).map fun xy' => (xy', G xy')) g).pmf xy = 0
        · simp [h0]
        · have heq := (hsupp xy h0).trans hxy0.symm
          have h1 : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = v := congrArg Prod.fst heq
          have h2 : transcriptBefore s t xy = π := congrArg (fun q => q.2.2) heq
          dsimp only; rw [h1, h2]
      · exact distExpect_const _ _
    refine Eq.trans ?_ hrhs.symm
    dsimp only
    by_cases hk : k.val % 2 = 1
    · rw [ite_eq_left hk]
      obtain ⟨A, B, hrect⟩ := simultaneous_prefix_finset_rect_bw s k.isLt.le v π
      have hxy0_in : x0 ∈ A ∧ xy0.2 ∈ B := (hrect x0 xy0.2).mp (Prod.ext rfl rfl)
      have hA_ne : A.Nonempty := ⟨x0, hxy0_in.1⟩
      have hB_ne : B.Nonempty := ⟨xy0.2, hxy0_in.2⟩
      have hG_iff : ∀ xy, G xy = g ↔ xy.1 = x0 ∧ xy.2 ∈ B := by
        intro xy; constructor
        · intro hG; have heq := hG.trans hxy0.symm
          have h1 : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = v := congrArg Prod.fst heq
          have h2 : transcriptBefore s t xy = π := congrArg (fun q => q.2.2) heq
          exact ⟨congrArg (fun q => q.2.1) heq, ((hrect xy.1 xy.2).mp (Prod.ext h1 h2)).2⟩
        · rintro ⟨hx, hyB⟩
          have hvp := (hrect xy.1 xy.2).mpr ⟨hx ▸ hxy0_in.1, hyB⟩
          rw [← hxy0]; exact Prod.ext (Prod.ext_iff.mp hvp).1 (Prod.ext hx (Prod.ext_iff.mp hvp).2)
      have hcd_eq : condDist ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, G xy)) g =
          (uniformOn B hB_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk⟩, v⟩) := by
        apply probDist_eq_of_pmf'; intro b
        rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd]
        have hC_pos : (0 : ℝ) < (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) := by positivity
        have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
        have hden : ((treeLaw T).map G).pmf g =
            (B.card : ℝ) / (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) := by
          simp only [ProbDist.map, treeLaw, ProbDist.prod, ProbDist.uniform]
          rw [Fintype.sum_prod_type]
          trans (∑ x' : TreeInput T 0, if x' = x0 then ∑ y' : TreeInput T 1, if y' ∈ B then
              1 / (Fintype.card (TreeInput T 0) : ℝ) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0 else 0)
          · apply Finset.sum_congr rfl; intro x' _
            by_cases hx' : x' = x0
            · rw [ite_eq_left hx']; apply Finset.sum_congr rfl; intro y' _
              by_cases hy' : y' ∈ B
              · rw [ite_eq_left ((hG_iff (x', y')).mpr ⟨hx', hy'⟩), ite_eq_left hy']
              · rw [ite_eq_right (fun h => hy' ((hG_iff (x', y')).mp h).2), ite_eq_right hy']
            · rw [ite_eq_right hx']; apply Finset.sum_eq_zero; intro y' _
              rw [ite_eq_right (fun h => hx' ((hG_iff (x', y')).mp h).1)]
          · rw [Finset.sum_eq_single x0]
            · rw [ite_eq_left rfl, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
            · intro x' _ hne; exact ite_eq_right hne
            · intro h; exact (h (Finset.mem_univ _)).elim
        have hnum : ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, G xy)).pmf (b, g) =
            ((uniformOn B hB_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk⟩, v⟩)).pmf b *
            ((B.card : ℝ) / (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ)) := by
          simp only [ProbDist.map, treeLaw, ProbDist.prod, ProbDist.uniform, uniformOn, Finset.sum_mul]
          rw [Fintype.sum_prod_type]
          trans (∑ x' : TreeInput T 0, if x' = x0 then ∑ y' : TreeInput T 1,
              if y' ∈ B ∧ y'.labels ⟨⟨k, hk⟩, v⟩ = b then
                1 / (Fintype.card (TreeInput T 0) : ℝ) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0 else 0)
          · apply Finset.sum_congr rfl; intro x' _
            by_cases hx' : x' = x0
            · rw [ite_eq_left hx']; apply Finset.sum_congr rfl; intro y' _
              by_cases hy' : y' ∈ B
              · have hG' : G (x', y') = g := (hG_iff (x', y')).mpr ⟨hx', hy'⟩
                have hv' : (treeProtocol T).prefix x' y' k.val k.isLt.le = v := congrArg Prod.fst (hG'.trans hxy0.symm)
                have hlbl : (treeProtocol T).transcript x' y' k = y'.labels ⟨⟨k, hk⟩, v⟩ := by
                  rw [(treeProtocol T).transcript_step x' y' k]
                  have heq : (fun i : Fin k.val => (treeProtocol T).transcript x' y' (Fin.castLE k.isLt.le i)) = v := by
                    funext i; exact ((treeProtocol T).prefix_castLE x' y' k.isLt.le le_rfl i).trans (congrFun hv' i)
                  rw [heq]; simp only [treeProtocol, hk, show ¬ k.val % 2 = 0 by omega, ↓reduceIte, ↓reduceDIte]; rfl
                by_cases hb : y'.labels ⟨⟨k, hk⟩, v⟩ = b
                · rw [ite_eq_left (Prod.ext (hlbl.trans hb) hG'), ite_eq_left ⟨hy', hb⟩]
                · rw [ite_eq_right (fun h => hb (hlbl.symm.trans (congrArg Prod.fst h))),
                      ite_eq_right (fun h => hb h.2)]
              · rw [ite_eq_right (fun h => hy' ((hG_iff (x', y')).mp (congrArg Prod.snd h)).2),
                    ite_eq_right (fun h => hy' h.1)]
            · rw [ite_eq_right hx']; apply Finset.sum_eq_zero; intro y' _
              rw [ite_eq_right (fun h => hx' ((hG_iff (x', y')).mp (congrArg Prod.snd h)).1)]
          · rw [Finset.sum_eq_single x0]
            · rw [ite_eq_left rfl]; apply Finset.sum_congr rfl; intro y' _
              by_cases hy' : y' ∈ B <;> by_cases hb : y'.labels ⟨⟨k, hk⟩, v⟩ = b
              · rw [ite_eq_left ⟨hy', hb⟩, ite_eq_left hb, ite_eq_left hy']; field_simp [hB_pos.ne', hC_pos.ne']
              · rw [ite_eq_right (fun h => hb h.2), ite_eq_right hb, zero_mul]
              · rw [ite_eq_right (fun h => hy' h.1), ite_eq_left hb, ite_eq_right hy', zero_mul]
              · rw [ite_eq_right (fun h => hy' h.1), ite_eq_right hb, zero_mul]
            · intro x' _ hne; exact ite_eq_right hne
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hnum, hden, mul_div_cancel_right₀ _ (div_pos hB_pos hC_pos).ne']
      rw [hcd_eq, shannonEntropy_bool]
      have hcd_snd := condDist_treeLaw_snd s k.val k.isLt.le t v π A B hA_ne hB_ne hrect
        (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk⟩, v⟩)
      rw [bitCondEntropy_eq_binaryEntropy]; congr 1
      rw [← hcd_snd]; unfold bitCondProb
      have hpos_vp : 0 < ((treeLaw T).map fun xy' =>
          ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy')).pmf (v, π) := by
        simp only [ProbDist.map]
        have htl : 0 < (treeLaw T).pmf xy0 := by simp only [treeLaw, ProbDist.prod, ProbDist.uniform]; positivity
        have hle := Finset.single_le_sum
          (f := fun xy' => if ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy') = (v, π)
            then (treeLaw T).pmf xy' else 0)
          (fun xy' _ => by split_ifs; exact (treeLaw T).nonneg _; exact le_rfl) (Finset.mem_univ xy0)
        rw [ite_eq_left (Prod.ext rfl rfl)] at hle; exact lt_of_lt_of_le htl (by convert hle)
      rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_vp),
          condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_vp), probDist_map_snd, probDist_map_snd]
      congr 1; simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xy' _
      by_cases hvp : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy') = (v, π)
      · have hv' : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = v := congrArg Prod.fst hvp
        have hlbl : (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.2.labels ⟨⟨k, hk⟩, v⟩ := by
          rw [(treeProtocol T).transcript_step xy'.1 xy'.2 k]
          have heq : (fun i : Fin k.val => (treeProtocol T).transcript xy'.1 xy'.2 (Fin.castLE k.isLt.le i)) = v := by
            funext i; exact ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl i).trans (congrFun hv' i)
          rw [heq]; simp only [treeProtocol, hk, show ¬ k.val % 2 = 0 by omega, ↓reduceIte, ↓reduceDIte]; rfl
        by_cases hc : xy'.2.labels ⟨⟨k, hk⟩, v⟩ = true
        · rw [ite_eq_left (Prod.ext hc hvp), ite_eq_left (Prod.ext (hlbl.trans hc) hvp)]
        · rw [ite_eq_right (fun hh => hc (congrArg Prod.fst hh)),
              ite_eq_right (fun hh => hc (hlbl.symm.trans (congrArg Prod.fst hh)))]
      · rw [ite_eq_right (fun hh => hvp (congrArg Prod.snd hh)),
            ite_eq_right (fun hh => hvp (congrArg Prod.snd hh))]
    · rw [ite_eq_right hk]
      have hev : k.val % 2 = 0 := by omega
      have hdet : ∀ xy, G xy = g →
          (treeProtocol T).transcript xy.1 xy.2 k = (treeProtocol T).transcript xy0.1 xy0.2 k := by
        intro xy hG; have heq := hG.trans hxy0.symm
        have hx : xy.1 = x0 := congrArg (fun q => q.2.1) heq
        have hv' : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = v := congrArg Prod.fst heq
        rw [(treeProtocol T).transcript_step xy.1 xy.2 k, (treeProtocol T).transcript_step xy0.1 xy0.2 k]
        have h1 : (fun i : Fin k.val => (treeProtocol T).transcript xy.1 xy.2 (Fin.castLE k.isLt.le i)) = v := by
          funext i; exact ((treeProtocol T).prefix_castLE xy.1 xy.2 k.isLt.le le_rfl i).trans (congrFun hv' i)
        have h2 : (fun i : Fin k.val => (treeProtocol T).transcript xy0.1 xy0.2 (Fin.castLE k.isLt.le i)) = v := by
          funext i; exact (treeProtocol T).prefix_castLE xy0.1 xy0.2 k.isLt.le le_rfl i
        rw [h1, h2, hx]; simp only [treeProtocol, hev, ↓reduceIte, ↓reduceDIte]; rfl
      set b0 := (treeProtocol T).transcript xy0.1 xy0.2 k
      have hpt : (condDist ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, G xy)) g).pmf b0 = 1 := by
        rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd]
        have hnum : ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, G xy)).pmf (b0, g) =
            ((treeLaw T).map G).pmf g := by
          simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xy _
          by_cases hG : G xy = g
          · rw [ite_eq_left (Prod.ext (hdet xy hG) hG), ite_eq_left hG]
          · rw [ite_eq_right (fun h => hG (congrArg Prod.snd h)), ite_eq_right hG]
        rw [hnum, div_self hpos.ne']
      rw [shannonEntropy_bool]
      by_cases hb0 : b0 = true
      · rw [← hb0, hpt]; simp [binaryEntropy, negPLogP, log2]
      · have hnot : (condDist ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, G xy)) g).pmf true = 0 := by
          have hsum := (condDist ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, G xy)) g).sum_one
          rw [Fintype.sum_bool] at hsum
          have hb0F : b0 = false := Bool.eq_false_iff.mpr hb0
          rw [hb0F] at hpt; linarith
        rw [hnot]; simp [binaryEntropy, negPLogP, log2]
  · have h0 : ((treeLaw T).map G).pmf g = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
    rw [h0, zero_mul, zero_mul]

set_option maxHeartbeats 600000 in
/-- **Total Bob-entropy drop across all `N` slots:**
`∑ t : Fin N, E[∑_{k odd} deltaBit k t] ≥ T / 2 - (binaryEntropy δ + δ * T)`. -/
theorem total_bob_drop_ge {T N : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (herr : avgTreeError strat ε hε hε' ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (T : ℝ) / 2 - (binaryEntropy δ + δ * (T : ℝ)) ≤
    ∑ t : Fin N, maskExpect ε hε hε' (fun e =>
      distExpect (treeLaw T) (fun xy =>
        ∑ k : Fin T, if k.val % 2 = 1 then deltaBit (strat.noiseless e) k t.val xy else 0)) := by
  -- Telescope `∑ t : Fin N, deltaBit = H_k(0) - H_k(N)`:
  have htel : ∀ e : Fin N → Bool,
      (∑ t : Fin N, distExpect (treeLaw T) (fun xy =>
        ∑ k : Fin T, if k.val % 2 = 1 then deltaBit (strat.noiseless e) k t.val xy else 0)) =
      (T : ℝ) / 2 - condEntropy ((treeLaw T).map fun xy =>
        ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) N xy))) := by
    intro e
    rw [← distExpect_sum, condEntropy_path_given_x_transcript strat e N]
    -- Show `H(P | X, Π_0) = T / 2`!
    have h0_eq : distExpect (treeLaw T) (fun xy =>
          ∑ k : Fin T, if k.val % 2 = 1 then
            bitCondEntropy (strat.noiseless e) k 0 ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore (strat.noiseless e) 0 xy)
          else 0) = (T : ℝ) / 2 := by
      rw [← condEntropy_path_given_x_transcript strat e 0]
      have hdrop : condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) 0 xy))) =
          condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1)) := by
        apply le_antisymm
        · have h := condEntropy_map_snd_le ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) 0 xy))) Prod.fst
          rw [probDist_map_map] at h; exact h
        · have h := condEntropy_map_snd_le ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1))
            (fun x : TreeInput T 0 => (x, (fun d : DeliveredBefore e 0 => (Nat.not_lt_zero _ d.2).elim : DeliveredBefore e 0 → Bool)))
          rw [probDist_map_map] at h
          have hmeq : ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) 0 xy))) =
              ((treeLaw T).map ((fun p => (p.1, (p.2, (fun d : DeliveredBefore e 0 => (Nat.not_lt_zero _ d.2).elim : DeliveredBefore e 0 → Bool)))) ∘
                fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1))) := by
            congr 1; funext xy; simp only [Function.comp_def]
            exact Prod.ext rfl (Prod.ext rfl (funext fun d => (Nat.not_lt_zero _ d.2).elim))
          rw [hmeq]; exact h
      rw [hdrop]
      have hta := tree_path_entropy_given_alice T
      obtain ⟨m, rfl⟩ := hTev
      have hm : Fintype.card {t : Fin (m + m) // t.val % 2 = 1} = m := by
        have eqv : {t : Fin (m + m) // t.val % 2 = 1} ≃ Fin m :=
          { toFun := fun t => ⟨t.1.val / 2, by have := t.1.isLt; omega⟩
            invFun := fun i => ⟨⟨2 * i.val + 1, by have := i.isLt; omega⟩, by dsimp; omega⟩
            left_inv := fun t => Subtype.ext (Fin.ext (by have := t.2; dsimp; omega))
            right_inv := fun i => Fin.ext (by dsimp; omega) }
        exact (Fintype.card_congr eqv).trans (Fintype.card_fin m)
      rw [hm] at hta; push_cast; linarith
    rw [← h0_eq, ← distExpect_sub]; congr 1; funext xy
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _
    by_cases hk : k.val % 2 = 1
    · simp only [hk, ↓reduceIte]
      have htN : ∀ n : ℕ, ∑ j ∈ Finset.range n, deltaBit (strat.noiseless e) k j xy =
          bitCondEntropy (strat.noiseless e) k 0 ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore (strat.noiseless e) 0 xy) -
          bitCondEntropy (strat.noiseless e) k n ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore (strat.noiseless e) n xy) := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; unfold deltaBit; ring
      rw [← htN N]; exact (Fin.sum_univ_eq_sum_range (fun j => deltaBit (strat.noiseless e) k j xy) N)
    · simp [hk]
  rw [← maskExpect_sum]
  have h1 : maskExpect ε hε hε' (fun e => ∑ t : Fin N, distExpect (treeLaw T) (fun xy =>
        ∑ k : Fin T, if k.val % 2 = 1 then deltaBit (strat.noiseless e) k t.val xy else 0)) =
      (T : ℝ) / 2 - maskExpect ε hε hε' (fun e =>
        condEntropy ((treeLaw T).map fun xy =>
          ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) N xy)))) := by
    have hcongr : (fun e => ∑ t : Fin N, distExpect (treeLaw T) (fun xy =>
          ∑ k : Fin T, if k.val % 2 = 1 then deltaBit (strat.noiseless e) k t.val xy else 0)) =
        (fun e => (T : ℝ) / 2 - condEntropy ((treeLaw T).map fun xy =>
          ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) N xy)))) := funext htel
    rw [hcongr, maskExpect_sub, maskExpect_const]
  rw [h1]
  -- Bound `maskExpect ε (fun e => H(P | X, Π_N(e))) ≤ H(P | X, heardAlice) ≤ binaryEntropy δ + δ * T`!
  have hle_ha : ∀ e : Fin N → Bool,
      condEntropy ((treeLaw T).map fun xy =>
        ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) N xy))) ≤
      condEntropy ((treeLaw T).map fun xy =>
        ((treeProtocol T).transcript xy.1 xy.2, (xy.1, heardAlice strat (xy, e)))) := by
    intro e
    let f_to_ha : (TreeInput T 0 × (DeliveredBefore e N → Bool)) → (TreeInput T 0 × (Fin N → Option Bool)) :=
      fun xπ => (xπ.1, fun u : Fin N =>
        if strat.schedule u = false then none
        else if he : e u = true then none
        else some (xπ.2 ⟨⟨u, Bool.eq_false_iff.mpr he⟩, u.isLt⟩))
    have hcomp : ∀ xy, f_to_ha (xy.1, transcriptBefore (strat.noiseless e) N xy) = (xy.1, heardAlice strat (xy, e)) := by
      intro xy; dsimp only [f_to_ha]; refine Prod.ext rfl (funext fun u => ?_)
      dsimp only [heardAlice, heard, transcriptBefore]
      have hcast := strat.run_castLE xy.1 xy.2 e u.isLt le_rfl (Fin.last u.val)
      have hcl : Fin.castLE u.isLt (Fin.last u.val) = u := Fin.ext rfl
      rw [hcl] at hcast
      by_cases hsched : strat.schedule u = false
      · simp [hsched]
      · simp only [hsched, ↓reduceIte, Fin.castLE_refl]
        rw [hcast, strat.run_last]
        by_cases he : e u = true
        · simp [he]
        · have heF : e u = false := Bool.eq_false_iff.mpr he
          simp only [he, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          congr 1
          have hrun_tr : ∀ (m : ℕ) (v : Fin N) (hv : e v = false), v.val = m →
              (strat.noiseless e).transcript xy.1 xy.2 ⟨v, hv⟩ =
              strat.send xy.1 xy.2 v (strat.run xy.1 xy.2 e v.val v.isLt.le) := by
            intro m; induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro v hv hvm
              rw [(strat.noiseless e).transcript_follows xy.1 xy.2 ⟨v, hv⟩]
              unfold OrderedStrategy.send
              have hseq : (fun j : Fin v.val => if h : e (Fin.castLE v.isLt.le j) = false then
                    some ((strat.noiseless e).transcript xy.1 xy.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none) =
                  strat.run xy.1 xy.2 e v.val v.isLt.le := by
                funext j
                have hci := strat.run_castLE xy.1 xy.2 e (by omega : j.val + 1 ≤ v.val) v.isLt.le (Fin.last j.val)
                have hcf : Fin.castLE (by omega : j.val + 1 ≤ v.val) (Fin.last j.val) = j := Fin.ext rfl
                rw [hcf] at hci; rw [hci]
                have hrl := strat.run_last xy.1 xy.2 e (Fin.castLE v.isLt.le j)
                dsimp only [Fin.val_castLE] at hrl; rw [hrl]
                by_cases hj : e (Fin.castLE v.isLt.le j) = false
                · simp only [hj, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                  exact congrArg some (ihm j.val (by omega) (Fin.castLE v.isLt.le j) hj rfl)
                · have hjT : e (Fin.castLE v.isLt.le j) = true := Bool.eq_true_of_not_eq_false hj
                  simp [hj, hjT]
              change (if strat.schedule v = true then strat.bob v xy.2 (heard strat.schedule true v.isLt.le (fun j : Fin v.val => if h : e (Fin.castLE v.isLt.le j) = false then some ((strat.noiseless e).transcript xy.1 xy.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none))
                      else strat.alice v xy.1 (heard strat.schedule false v.isLt.le (fun j : Fin v.val => if h : e (Fin.castLE v.isLt.le j) = false then some ((strat.noiseless e).transcript xy.1 xy.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none))) =
                     (if strat.schedule v = true then strat.bob v xy.2 (heard strat.schedule true v.isLt.le (strat.run xy.1 xy.2 e v.val v.isLt.le))
                      else strat.alice v xy.1 (heard strat.schedule false v.isLt.le (strat.run xy.1 xy.2 e v.val v.isLt.le)))
              rw [hseq]
          exact congrArg some (hrun_tr u.val u heF rfl)
    have hle := condEntropy_map_snd_le ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) N xy))) f_to_ha
    rw [probDist_map_map] at hle
    refine le_trans hle (le_of_eq (congrArg condEntropy (congrArg (fun g => (treeLaw T).map g) (funext fun xy => ?_))))
    simp only [Function.comp_def, hcomp xy]
  have hmask_le : maskExpect ε hε hε' (fun e =>
        condEntropy ((treeLaw T).map fun xy =>
          ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) N xy)))) ≤
      condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, heardAlice strat xye))) := by
    calc maskExpect ε hε hε' (fun e => condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) N xy))))
        ≤ maskExpect ε hε hε' (fun e => condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2, (xy.1, heardAlice strat (xy, e))))) :=
          maskExpect_mono hle_ha
      _ = condEntropy ((jointLaw T N ε hε hε').map fun xye =>
            ((treeProtocol T).transcript xye.1.1 xye.1.2, ((xye.1.1, heardAlice strat xye), xye.2))) :=
          (condEntropy_jointLaw_eq_maskExpect hε hε' _ _).symm
      _ ≤ condEntropy ((jointLaw T N ε hε hε').map fun xye =>
            ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, heardAlice strat xye))) := by
          have h := condEntropy_map_snd_le ((jointLaw T N ε hε hε').map fun xye =>
            ((treeProtocol T).transcript xye.1.1 xye.1.2, ((xye.1.1, heardAlice strat xye), xye.2))) Prod.fst
          rw [probDist_map_map] at h; exact h
  -- Apply `fano_bits_bound` with Alice's decoder `strat.decodeAlice`!
  have hfano : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, heardAlice strat xye))) ≤
      binaryEntropy δ + δ * (T : ℝ) := by
    apply fano_bits_bound _ (fun xh => strat.decodeAlice xh.1 xh.2) _ hδ1
    rw [distExpect_map]
    refine le_trans (distExpect_mono _ fun xye => ?_) herr
    dsimp only [Function.comp_def]
    by_cases h : strat.outputs xye.1.1 xye.1.2 xye.2 =
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2)
    · have h1 : strat.decodeAlice xye.1.1 (heardAlice strat xye) = (treeProtocol T).transcript xye.1.1 xye.1.2 :=
        congrArg Prod.fst h
      rw [ite_eq_left h1, ite_eq_left h]
    · split_ifs <;> norm_num
  linarith

set_option maxHeartbeats 600000 in
/-- **Half-block shift (`main.tex` line 522):**
There exists `off ∈ ({0, L} : Finset ℕ)` with `K = (N - off) / (2 * L)` such that the World-0
total Bob-entropy drop across `goodBlocksSafe strat.schedule off L K` is at least
`(1 / 2) * (T / 2 - (binaryEntropy δ + δ * T) - 3 * L) - L * (K - |goodBlocksSafe|) - |goodBlocksSafe| * (1 - (1 - ε)^(2L)) * (L / 2)`. -/
theorem exists_offset_world0_bob_drop_ge {T N : ℕ} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (herr : avgTreeError strat ε hε hε' ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (L : ℕ) (hLeven : Even L) (hL : 2 ≤ L) (hN : 2 * L ≤ N) :
    ∃ off : ℕ, ∃ hoff : off = 0 ∨ off = L,
      let K := (N - off) / (2 * L)
      have hK : off + 2 * L * K ≤ N := by
        dsimp only [K]
        have h1 : 2 * L * ((N - off) / (2 * L)) ≤ N - off := Nat.mul_div_le (N - off) (2 * L)
        rcases hoff with rfl | rfl
        · simp only [Nat.sub_zero, zero_add] at h1 ⊢; exact h1
        · omega
      (1 / 2 : ℝ) * ((T : ℝ) / 2 - (binaryEntropy δ + δ * (T : ℝ)) - 3 * (L : ℝ)) -
        (L : ℝ) * ((K : ℝ) - ((goodBlocksSafe strat.schedule off L K hK).card : ℝ)) -
        ((goodBlocksSafe strat.schedule off L K hK).card : ℝ) * (1 - (1 - ε) ^ (2 * L)) * ((L / 2 : ℕ) : ℝ) ≤
      ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
        maskExpect ε hε hε' (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0)) := by
  let D_slot : Fin N → (Fin N → Bool) → ℝ := fun t e =>
    distExpect (treeLaw T) (fun xy =>
      ∑ k : Fin T, if k.val % 2 = 1 then deltaBit (strat.noiseless e) k t.val xy else 0)
  let d : Fin N → ℝ := fun t => maskExpect ε hε hε' (D_slot t)
  have hd_le_one : ∀ t e, D_slot t e ≤ 1 := fun t e => by
    have hD_eq : D_slot t e =
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) t.val xy))) -
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) (t.val + 1) xy))) := by
      rw [condEntropy_path_given_x_transcript strat e t.val, condEntropy_path_given_x_transcript strat e (t.val + 1), ← distExpect_sub]
      dsimp only [D_slot]; congr 1; funext xy; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp [deltaBit]
    rw [hD_eq]
    by_cases he : e t = true
    · -- Erased slot: `transcriptBefore (t+1)` is determined by `transcriptBefore t`, so drop is `0 ≤ 1`!
      let f_tr : (TreeInput T 0 × (DeliveredBefore e t.val → Bool)) → (TreeInput T 0 × (DeliveredBefore e (t.val + 1) → Bool)) :=
        fun xπ => (xπ.1, fun d => xπ.2 ⟨d.1, by
          have hlt : d.1.1.val < t.val + 1 := d.2
          have hne : d.1.1 ≠ t := fun h => by
            have hd2 := d.1.2; rw [h, he] at hd2; exact absurd hd2 (by decide)
          have : d.1.1.val ≠ t.val := fun h => hne (Fin.ext h)
          omega⟩)
      have hle := condEntropy_map_snd_le ((treeLaw T).map fun xy =>
        ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) t.val xy))) f_tr
      rw [probDist_map_map] at hle
      have heq : ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) (t.val + 1) xy))) =
          ((treeLaw T).map ((fun p => (p.1, f_tr p.2)) ∘ fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) t.val xy)))) := rfl
      rw [heq]; linarith
    · -- Delivered slot: `transcriptBefore (t+1)` is determined by `(transcriptBefore t, bit_t)`!
      have heF : e t = false := Bool.eq_false_iff.mpr he
      let bit_t : TreeInput T 0 × TreeInput T 1 → Bool := fun xy =>
        transcriptBefore (strat.noiseless e) (t.val + 1) xy ⟨⟨t, heF⟩, Nat.lt_succ_self t.val⟩
      -- Chain rule: `H(P | X, Π_t) - H(P | X, Π_t, bit_t) = H(bit_t | X, Π_t) - H(bit_t | P, X, Π_t) ≤ 1`!
      have hch1 := condEntropy_pair ((treeLaw T).map fun xy =>
        ((treeProtocol T).transcript xy.1 xy.2, (bit_t xy, (xy.1, transcriptBefore (strat.noiseless e) t.val xy))))
      have hch2 := condEntropy_pair ((treeLaw T).map fun xy =>
        (bit_t xy, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) t.val xy))))
      simp only [probDist_map_map] at hch1 hch2
      have hsw : condEntropy ((treeLaw T).map fun xy => (((treeProtocol T).transcript xy.1 xy.2, bit_t xy), (xy.1, transcriptBefore (strat.noiseless e) t.val xy))) =
          condEntropy ((treeLaw T).map fun xy => ((bit_t xy, (treeProtocol T).transcript xy.1 xy.2), (xy.1, transcriptBefore (strat.noiseless e) t.val xy))) := by
        have h := condEntropy_map_equiv_fst ((treeLaw T).map fun xy => (((treeProtocol T).transcript xy.1 xy.2, bit_t xy), (xy.1, transcriptBefore (strat.noiseless e) t.val xy))) (Equiv.prodComm _ _)
        rw [probDist_map_map] at h; exact h.symm
      have hbit_le : condEntropy ((treeLaw T).map fun xy => (bit_t xy, (xy.1, transcriptBefore (strat.noiseless e) t.val xy))) ≤ 1 := by
        rw [condEntropy_eq_expect]
        refine (distExpect_mono _ fun g => ?_).trans (distExpect_const _ 1).le
        rw [shannonEntropy_bool]
        have hs := (condDist ((treeLaw T).map fun xy => (bit_t xy, (xy.1, transcriptBefore (strat.noiseless e) t.val xy))) g).sum_one
        rw [Fintype.sum_bool] at hs
        exact binaryEntropy_le_one (ProbDist.nonneg _ _) (by linarith [ProbDist.nonneg (condDist ((treeLaw T).map fun xy => (bit_t xy, (xy.1, transcriptBefore (strat.noiseless e) t.val xy))) g) false])
      have hnn2 : 0 ≤ condEntropy ((treeLaw T).map fun xy => (bit_t xy, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) t.val xy)))) := by
        rw [condEntropy_eq_expect]
        refine (distExpect_const _ 0).symm.le.trans (distExpect_mono _ fun g => ?_)
        rw [shannonEntropy_bool]
        have hs := (condDist ((treeLaw T).map fun xy => (bit_t xy, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) t.val xy)))) g).sum_one
        rw [Fintype.sum_bool] at hs
        exact binaryEntropy_nonneg (ProbDist.nonneg _ _) (by linarith [ProbDist.nonneg (condDist ((treeLaw T).map fun xy => (bit_t xy, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) t.val xy)))) g) false])
      -- And `(bit_t, (X, Π_t))` determines `(X, Π_{t+1})`, so `H(P | bit_t, X, Π_t) ≤ H(P | X, Π_{t+1})`!
      let f_tr : (Bool × (TreeInput T 0 × (DeliveredBefore e t.val → Bool))) → (TreeInput T 0 × (DeliveredBefore e (t.val + 1) → Bool)) :=
        fun bxπ => (bxπ.2.1, fun d => if hlt : d.1.1.val < t.val then bxπ.2.2 ⟨d.1, hlt⟩ else bxπ.1)
      have hle_tr := condEntropy_map_snd_le ((treeLaw T).map fun xy =>
        ((treeProtocol T).transcript xy.1 xy.2, (bit_t xy, (xy.1, transcriptBefore (strat.noiseless e) t.val xy)))) f_tr
      rw [probDist_map_map] at hle_tr
      have heq_tr : ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore (strat.noiseless e) (t.val + 1) xy))) =
          ((treeLaw T).map ((fun p => (p.1, f_tr p.2)) ∘ fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2, (bit_t xy, (xy.1, transcriptBefore (strat.noiseless e) t.val xy))))) := by
        congr 1; funext xy; dsimp only [Function.comp_def, f_tr]
        refine Prod.ext rfl (Prod.ext rfl (funext fun d => ?_))
        dsimp only [bit_t]; split_ifs with hlt
        · rfl
        · have hdeq : d = ⟨⟨t, heF⟩, Nat.lt_succ_self t.val⟩ := by
            have hd2 : d.1.1.val < t.val + 1 := d.2
            exact Subtype.ext (Subtype.ext (Fin.ext (show d.1.1.val = t.val by omega)))
          rw [hdeq]
      rw [← heq_tr] at hle_tr
      dsimp only [Function.comp_def] at hch1 hch2
      linarith
  have hd_nn : ∀ t e, 0 ≤ D_slot t e := fun t e => by
    dsimp only [D_slot]; rw [distExpect_sum]; apply Finset.sum_nonneg; intro k _
    by_cases hk : k.val % 2 = 1
    · simp only [hk, ↓reduceIte]
      have h := bitCondEntropy_supermartingale_interval (strat.noiseless e) k t.val (t.val + 1) (Nat.le_succ _) (fun _ _ => True)
      simpa [deltaBit] using h
    · simp only [hk, ↓reduceIte]; rw [distExpect_const]
  have hd_avg_le : ∀ t, d t ≤ 1 := fun t =>
    (maskExpect_mono (fun e => hd_le_one t e)).trans (maskExpect_const 1).le
  have hd_avg_nn : ∀ t, 0 ≤ d t := fun t =>
    (maskExpect_const 0).symm.le.trans (maskExpect_mono (fun e => hd_nn t e))
  -- Define `K0 = N / (2 * L)` and `KL = (N - L) / (2 * L)`:
  set K0 := N / (2 * L)
  set KL := (N - L) / (2 * L)
  have hK0 : 0 + 2 * L * K0 ≤ N := by dsimp only [K0]; linarith [Nat.mul_div_le N (2 * L)]
  have hKL : L + 2 * L * KL ≤ N := by
    dsimp only [KL]
    have h1 := Nat.mul_div_le (N - L) (2 * L)
    by_cases hLN : L ≤ N
    · omega
    · have : N - L = 0 := by omega
      rw [this] at h1; simp at h1
      -- Wait: if `N < L`, `L + 2 * L * 0 = L > N`! Wait: let's check `hN` hypothesis!
      omega
  let S0 : ℝ := ∑ r : Fin K0, ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf 0 L r.val t), d t
  let SL : ℝ := ∑ r : Fin KL, ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf L L r.val t), d t
  -- Every slot `t` with `L ≤ t.val ∧ t.val < N - 2 * L` lies in `inSecondHalf 0 L r` OR `inSecondHalf L L r'`!
  have hcover : (∑ t : Fin N, d t) - 3 * (L : ℝ) ≤ S0 + SL := by
    have hdisj : ∀ (off : ℕ) (K : ℕ),
        (∑ r : Fin K, ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin N => ∃ r : Fin K, inSecondHalf off L r.val t), d t := by
      intro off K
      rw [← Finset.sum_biUnion]
      · congr 1; ext t; simp
      · intro r1 _ r2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro t ht1 ht2
        have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
        unfold inSecondHalf blockStart at h1 h2
        apply hne; apply Fin.ext
        by_contra hne'; rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
        · have : 2 * L * (r1.val + 1) ≤ 2 * L * r2.val := Nat.mul_le_mul_left _ hlt
          have : 2 * L * (r1.val + 1) = 2 * L * r1.val + 2 * L := by ring
          omega
        · have : 2 * L * (r2.val + 1) ≤ 2 * L * r1.val := Nat.mul_le_mul_left _ hgt
          have : 2 * L * (r2.val + 1) = 2 * L * r2.val + 2 * L := by ring
          omega
    dsimp only [S0, SL]; rw [hdisj 0 K0, hdisj L KL]
    set U0 := Finset.univ.filter (fun t : Fin N => ∃ r : Fin K0, inSecondHalf 0 L r.val t)
    set UL := Finset.univ.filter (fun t : Fin N => ∃ r : Fin KL, inSecondHalf L L r.val t)
    have hdisj0L : Disjoint U0 UL := by
      rw [Finset.disjoint_left]; intro t ht0 htL
      obtain ⟨r0, hr0⟩ := (Finset.mem_filter.mp ht0).2
      obtain ⟨rL, hrL⟩ := (Finset.mem_filter.mp htL).2
      unfold inSecondHalf blockStart at hr0 hrL
      have hq0 : t.val / L = 2 * r0.val + 1 := by
        have h1 : (2 * r0.val + 1) * L = 2 * L * r0.val + L := by ring
        have h2 : (2 * r0.val + 1 + 1) * L = 2 * L * r0.val + 2 * L := by ring
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      have hqL : t.val / L = 2 * rL.val + 2 := by
        have h1 : (2 * rL.val + 2) * L = L + 2 * L * rL.val + L := by ring
        have h2 : (2 * rL.val + 2 + 1) * L = L + 2 * L * rL.val + 2 * L := by ring
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      omega
    rw [← Finset.sum_union hdisj0L]
    have hdiff : (∑ t : Fin N, d t) - ∑ t ∈ U0 ∪ UL, d t = ∑ t ∈ Finset.univ \ (U0 ∪ UL), d t := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (U0 ∪ UL))]; ring
    -- Every `t ∈ Finset.univ \ (U0 ∪ UL)` has `t.val < L ∨ N - 2 * L ≤ t.val`, so at most `3 * L` slots!
    have hsub : Finset.univ \ (U0 ∪ UL) ⊆ Finset.univ.filter (fun t : Fin N => t.val < L ∨ N - 2 * L ≤ t.val) := by
      intro t ht
      have hnot := (Finset.mem_sdiff.mp ht).2
      rw [Finset.mem_union] at hnot; push Not at hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hmid; push Not at hmid
      have hq_ge : 1 ≤ t.val / L := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
      by_cases hodd : (t.val / L) % 2 = 1
      · apply hnot.1; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        set r0 := (t.val / L) / 2
        have hq : t.val / L = 2 * r0 + 1 := by omega
        have hdiv := Nat.div_mul_le_self t.val L
        have h2 : t.val < 2 * L * r0 + 2 * L := by
          have hd := Nat.div_add_mod t.val L
          have hm := Nat.mod_lt t.val (by omega : 0 < L)
          have : L * (t.val / L) = 2 * L * r0 + L := by rw [hq]; ring
          omega
        have hm1 : (2 * r0 + 1) * L = 2 * L * r0 + L := by ring
        have hm2 : (2 * r0 + 1 + 1) * L = 2 * L * r0 + 2 * L := by ring
        have hm3 : (r0 + 1) * (2 * L) = 2 * L * r0 + 2 * L := by ring
        have hdiv' : 2 * L * r0 + L ≤ t.val := by rw [← hm1, ← hq]; exact hdiv
        have hr0_lt : r0 < K0 := by
          dsimp only [K0]
          exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [hm3]; omega))
        refine ⟨⟨r0, hr0_lt⟩, ?_⟩
        unfold inSecondHalf blockStart; dsimp only
        omega
      · apply hnot.2; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        set rL := (t.val / L) / 2 - 1
        have hq : t.val / L = 2 * (rL + 1) := by omega
        have hdiv := Nat.div_mul_le_self t.val L
        have h2 : t.val < L + 2 * L * rL + 2 * L := by
          have hd := Nat.div_add_mod t.val L
          have hm := Nat.mod_lt t.val (by omega : 0 < L)
          have : L * (t.val / L) = L + 2 * L * rL + L := by rw [hq]; ring
          omega
        have hm1 : (2 * (rL + 1)) * L = L + 2 * L * rL + L := by ring
        have hm2 : (2 * (rL + 1) + 1) * L = L + 2 * L * rL + 2 * L := by ring
        have hm3 : (rL + 1) * (2 * L) = 2 * L * rL + 2 * L := by ring
        have hdiv' : L + 2 * L * rL + L ≤ t.val := by rw [← hm1, ← hq]; exact hdiv
        have hrL_lt : rL < KL := by
          dsimp only [KL]
          exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [hm3]; omega))
        refine ⟨⟨rL, hrL_lt⟩, ?_⟩
        unfold inSecondHalf blockStart; dsimp only
        omega
    have hcard_le : (Finset.univ.filter (fun t : Fin N => t.val < L ∨ N - 2 * L ≤ t.val)).card ≤ 3 * L := by
      have h1 : (Finset.univ.filter (fun t : Fin N => t.val < L)).card ≤ L := by
        calc (Finset.univ.filter (fun t : Fin N => t.val < L)).card
            ≤ (Finset.range L).card := by
              apply Finset.card_le_card_of_injOn Fin.val (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
              intro a _ b _ h; exact Fin.ext h
          _ = L := Finset.card_range L
      have h2 : (Finset.univ.filter (fun t : Fin N => N - 2 * L ≤ t.val)).card ≤ 2 * L := by
        calc (Finset.univ.filter (fun t : Fin N => N - 2 * L ≤ t.val)).card
            ≤ (Finset.range (2 * L)).card := by
              apply Finset.card_le_card_of_injOn (fun t : Fin N => t.val - (N - 2 * L))
                (fun t ht => Finset.mem_range.mpr (by dsimp only; have := t.isLt; have := (Finset.mem_filter.mp ht).2; omega))
              intro a ha b hb h; dsimp only at h
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by omega)
          _ = 2 * L := Finset.card_range (2 * L)
      have hun : Finset.univ.filter (fun t : Fin N => t.val < L ∨ N - 2 * L ≤ t.val) =
          Finset.univ.filter (fun t : Fin N => t.val < L) ∪ Finset.univ.filter (fun t : Fin N => N - 2 * L ≤ t.val) := by
        ext t; simp
      rw [hun]; exact (Finset.card_union_le _ _).trans (by omega)
    have hle_3L : ∑ t ∈ Finset.univ \ (U0 ∪ UL), d t ≤ 3 * (L : ℝ) := by
      calc ∑ t ∈ Finset.univ \ (U0 ∪ UL), d t ≤ ∑ _t ∈ Finset.univ \ (U0 ∪ UL), (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => hd_avg_le t
        _ = ((Finset.univ \ (U0 ∪ UL)).card : ℝ) := by simp
        _ ≤ (3 * L : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans hcard_le
        _ = 3 * (L : ℝ) := by push_cast; ring
    linarith
  -- Pick whichever of `off = 0` or `off = L` has the larger sum!
  have htot := total_bob_drop_ge hε hε' hTev strat herr hδ1
  -- Common reduction for ANY `off` with `hK : off + 2 * L * K ≤ N`:
  have hreduce : ∀ (off K : ℕ) (hK : off + 2 * L * K ≤ N),
      (∑ r : Fin K, ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t) -
        (L : ℝ) * ((K : ℝ) - ((goodBlocksSafe strat.schedule off L K hK).card : ℝ)) -
        ((goodBlocksSafe strat.schedule off L K hK).card : ℝ) * (1 - (1 - ε) ^ (2 * L)) * ((L / 2 : ℕ) : ℝ) ≤
      ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
        maskExpect ε hε hε' (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0)) := by
    intro off K hK
    set R' := goodBlocksSafe strat.schedule off L K hK
    -- Step A: Bad blocks `r ∉ R'` each contribute at most `L`:
    have hbad : (∑ r : Fin K, ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t) -
        (∑ r ∈ R', ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t) ≤
        (L : ℝ) * ((K : ℝ) - (R'.card : ℝ)) := by
      have hsdiff : (∑ r : Fin K, ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t) -
          (∑ r ∈ R', ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t) =
          ∑ r ∈ Finset.univ \ R', ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t := by
        rw [← Finset.sum_sdiff (Finset.subset_univ R')]; ring
      rw [hsdiff]
      calc ∑ r ∈ Finset.univ \ R', ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t
          ≤ ∑ _r ∈ Finset.univ \ R', (L : ℝ) := by
            apply Finset.sum_le_sum; intro r _
            have hcard : (Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t)).card ≤ L := by
              calc (Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t)).card
                  ≤ (Finset.range L).card := by
                    apply Finset.card_le_card_of_injOn (fun t : Fin N => t.val - (blockStart off L r.val + L))
                      (fun t ht => Finset.mem_range.mpr (by dsimp only; have h := (Finset.mem_filter.mp ht).2; unfold inSecondHalf blockStart at h; unfold blockStart; omega))
                    intro a ha b hb h; dsimp only at h
                    have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
                    unfold inSecondHalf blockStart at ha' hb'; unfold blockStart at h; exact Fin.ext (by omega)
                _ = L := Finset.card_range L
            calc ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t
                ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), (1 : ℝ) :=
                  Finset.sum_le_sum fun t _ => hd_avg_le t
              _ = ((Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t)).card : ℝ) := by simp
              _ ≤ (L : ℝ) := by exact_mod_cast hcard
        _ = (L : ℝ) * (((Finset.univ \ R').card : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = (L : ℝ) * ((K : ℝ) - (R'.card : ℝ)) := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (by simpa using Finset.card_le_univ R')]
    -- Step B: For each `r ∈ R'`, split `e` into `S_r^{(0)}` vs `¬ S_r^{(0)}`!
    have hper_r : ∀ r ∈ R',
        (∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t) -
          (1 - (1 - ε) ^ (2 * L)) * ((L / 2 : ℕ) : ℝ) ≤
        maskExpect ε hε hε' (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0)) := by
      intro r hr
      have hgood : isGoodBlock strat.schedule off L K hK r :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have hcard_bob : (secondHalfBob strat.schedule off L r.val).card = L / 2 :=
        secondHalfBob_card strat.schedule off L K hLeven hL hK (Finset.mem_filter.mp hr).1
      have hb_le : blockStart off L r.val + 2 * L ≤ N := by
        unfold blockStart; have := r.isLt
        calc off + 2 * L * r.val + 2 * L = off + 2 * L * (r.val + 1) := by ring
          _ ≤ off + 2 * L * K := Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
          _ ≤ N := hK
      -- Telescoping for any `e`: `∑_{t ∈ inSecondHalf} D_slot t e = E[∑_{k odd} (H_k(c_r) - H_k(b_r))]`!
      let F : (Fin N → Bool) → ℝ := fun e =>
        ∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), D_slot t e
      have hF_le_half : ∀ e, F e ≤ ((L / 2 : ℕ) : ℝ) := fun e => by
        dsimp only [F]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t))
              (fun t => strat.schedule t = true)]
        have h1 : (Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t)).filter (fun t => strat.schedule t = true) =
            secondHalfBob strat.schedule off L r.val := by ext t; unfold secondHalfBob; simp [and_comm]
        have h0 : ∑ t ∈ (Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t)).filter (fun t => ¬ strat.schedule t = true),
            D_slot t e = 0 := by
          apply Finset.sum_eq_zero; intro t ht
          have hsF : strat.schedule t = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp ht).2
          dsimp only [D_slot]
          trans (distExpect (treeLaw T) (fun _ => (0 : ℝ)))
          · congr 1; funext xy; apply Finset.sum_eq_zero; intro k _
            split_ifs with hk; exact deltaBit_eq_zero_of_alice_or_erased strat e k hk t (Or.inr hsF) xy; rfl
          · exact distExpect_const _ 0
        rw [h1, h0, add_zero]
        calc ∑ t ∈ secondHalfBob strat.schedule off L r.val, D_slot t e
            ≤ ∑ _t ∈ secondHalfBob strat.schedule off L r.val, (1 : ℝ) := Finset.sum_le_sum fun t _ => hd_le_one t e
          _ = ((L / 2 : ℕ) : ℝ) := by simp [hcard_bob]
      have hF_nn : ∀ e, 0 ≤ F e := fun e => Finset.sum_nonneg fun t _ => hd_nn t e
      have hF_telesc : ∀ e, F e = distExpect (treeLaw T) (fun xy =>
          ∑ k : Fin T, if k.val % 2 = 1 then
            bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) -
            bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + 2 * L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy)
          else 0) := by
        intro e; dsimp only [F, D_slot]; rw [← distExpect_sum]; congr 1; funext xy
        have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t),
              ∑ k : Fin T, if k.val % 2 = 1 then deltaBit (strat.noiseless e) k t.val xy else 0) =
            ∑ j ∈ Finset.range L, ∑ k : Fin T, if k.val % 2 = 1 then deltaBit (strat.noiseless e) k (blockStart off L r.val + L + j) xy else 0 := by
          apply Finset.sum_bij (fun t ht => t.val - (blockStart off L r.val + L))
          · intro t ht; have h := (Finset.mem_filter.mp ht).2; unfold inSecondHalf at h; exact Finset.mem_range.mpr (by omega)
          · intro t1 ht1 t2 ht2 hEq; have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
            unfold inSecondHalf at h1 h2; exact Fin.ext (by omega)
          · intro j hj; have hj' := Finset.mem_range.mp hj
            exact ⟨⟨blockStart off L r.val + L + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold inSecondHalf; dsimp; omega⟩, by dsimp; omega⟩
          · intro t ht; have h := (Finset.mem_filter.mp ht).2; unfold inSecondHalf at h
            congr 1; funext k; split_ifs; congr 1; omega; rfl
        rw [hbij, Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
        by_cases hk : k.val % 2 = 1
        · simp only [hk, ↓reduceIte]
          have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n, deltaBit (strat.noiseless e) k (blockStart off L r.val + L + j) xy =
              bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L + n)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L + n) xy) := by
            intro n; induction n with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih]; unfold deltaBit
                           rw [show blockStart off L r.val + L + (n + 1) = blockStart off L r.val + L + n + 1 by omega]; ring
          rw [htel L, show blockStart off L r.val + L + L = blockStart off L r.val + 2 * L by omega]
        · simp [hk]
      -- Split `maskExpect ε F` into `S_r^{(0)}` and `¬ S_r^{(0)}`!
      rw [show (∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t), d t) = maskExpect ε hε hε' F from
            (maskExpect_sum hε hε' _ _).symm]
      have hsplit : maskExpect ε hε hε' F =
          maskExpect ε hε hε' (fun e => if ∀ t : Fin N, inBlock off L r.val t → e t = false then F e else 0) +
          maskExpect ε hε hε' (fun e => if ∀ t : Fin N, inBlock off L r.val t → e t = false then 0 else F e) := by
        rw [← maskExpect_add]; congr 1; funext e; split_ifs <;> ring
      rw [hsplit]
      have hW0_part : maskExpect ε hε hε' (fun e => if ∀ t : Fin N, inBlock off L r.val t → e t = false then F e else 0) ≤
          maskExpect ε hε hε' (fun e => F (maskW0 off L r.val e)) := by
        rw [← maskW0_expect_eq_ind hε hε' off L r.val hb_le F]
        have hpow_le : (1 - ε) ^ (2 * L) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hnn : 0 ≤ maskExpect ε hε hε' (fun e => F (maskW0 off L r.val e)) :=
          (maskExpect_const 0).symm.le.trans (maskExpect_mono fun e => hF_nn _)
        nlinarith
      have hfail_part : maskExpect ε hε hε' (fun e => if ∀ t : Fin N, inBlock off L r.val t → e t = false then 0 else F e) ≤
          (1 - (1 - ε) ^ (2 * L)) * ((L / 2 : ℕ) : ℝ) := by
        calc maskExpect ε hε hε' (fun e => if ∀ t : Fin N, inBlock off L r.val t → e t = false then 0 else F e)
            ≤ maskExpect ε hε hε' (fun e => if ∀ t : Fin N, inBlock off L r.val t → e t = false then 0 else ((L / 2 : ℕ) : ℝ)) :=
              maskExpect_mono fun e => by split_ifs; exact le_rfl; exact hF_le_half e
          _ = (1 - (1 - ε) ^ (2 * L)) * ((L / 2 : ℕ) : ℝ) := by
              have h1 := maskW0_expect_eq_ind hε hε' off L r.val hb_le (fun _ => ((L / 2 : ℕ) : ℝ))
              rw [maskExpect_const] at h1
              have h2 : maskExpect ε hε hε' (fun e => if ∀ t : Fin N, inBlock off L r.val t → e t = false then ((L / 2 : ℕ) : ℝ) else 0) +
                  maskExpect ε hε hε' (fun e => if ∀ t : Fin N, inBlock off L r.val t → e t = false then 0 else ((L / 2 : ℕ) : ℝ)) =
                  ((L / 2 : ℕ) : ℝ) := by
                rw [← maskExpect_add]
                trans (maskExpect (n := N) ε hε hε' (fun _ => ((L / 2 : ℕ) : ℝ)))
                · congr 1; funext e; split_ifs <;> ring
                · exact maskExpect_const _
              linarith
      have hcongr : maskExpect ε hε hε' (fun e => F (maskW0 off L r.val e)) =
          maskExpect ε hε hε' (fun e => distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0)) := by
        congr 1; funext e; exact hF_telesc (maskW0 off L r.val e)
      linarith
    have hsum_r := Finset.sum_le_sum hper_r
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_r
    linarith
  by_cases h0L : S0 ≥ SL
  · refine ⟨0, Or.inl rfl, ?_⟩
    have hS0 : (1 / 2 : ℝ) * ((T : ℝ) / 2 - (binaryEntropy δ + δ * (T : ℝ)) - 3 * (L : ℝ)) ≤ S0 := by linarith
    have hr0 := hreduce 0 K0 hK0
    dsimp only [K0, S0] at hr0 hS0 ⊢
    simp only [Nat.sub_zero]
    linarith
  · refine ⟨L, Or.inr rfl, ?_⟩
    have hSL : (1 / 2 : ℝ) * ((T : ℝ) / 2 - (binaryEntropy δ + δ * (T : ℝ)) - 3 * (L : ℝ)) ≤ SL := by linarith
    have hrL := hreduce L KL hKL
    dsimp only [KL, SL] at hrL hSL ⊢
    linarith

set_option maxHeartbeats 800000 in
/-- **Combined World-1 Bob entropy-drop lower bound (`main.tex` eq. (524)–(525)):**
For any offset `off` with `off + 2 * L * K ≤ N`, `R' = goodBlocksSafe`, assuming `0 < ε < 1`,
averages `world1_vs_world0_bob_drop_transfer` and `old_bits_drop_sum_fixed_le` over all
`r ∈ R'` and `tStar ∈ firstHalfAlice r` (using concavity of `binaryEntropy` on `bar_ζ`). -/
theorem world1_bob_drop_lower {T N : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hLeven : Even L) (hL : 2 ≤ L) (hK : off + 2 * L * K ≤ N)
    (hK'_pos : 0 < (goodBlocksSafe strat.schedule off L K hK).card) :
    let R' := goodBlocksSafe strat.schedule off L K hK
    let P := jointLaw T N ε hε0.le hε1.le
    let bar_ζ := (1 / (R'.card : ℝ)) * ∑ r ∈ R', (2 / (L : ℝ)) *
      ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        distExpect P (fun xye => if blockAgreeEvent hK strat r tStar xye then (0 : ℝ) else 1)
    ((L / 2 : ℕ) : ℝ) *
      ((∑ r ∈ R', maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0))) -
        (1 / (1 - ε) ^ (2 * L)) * (theta0 * ((T : ℝ) / 2)) -
        2 * (R'.card : ℝ) * (binaryEntropy bar_ζ + bar_ζ * ((L / 2 : ℕ) : ℝ))) ≤
    ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
      ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
        maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy)) := by
  intro R' P bar_ζ
  have hL_half_pos : (0 : ℝ) < ((L / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < L / 2 by omega)
  have hK'_r : (0 : ℝ) < (R'.card : ℝ) := by exact_mod_cast hK'_pos
  have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_eq : ((L / 2 : ℕ) : ℝ) = (L : ℝ) / 2 := by
    obtain ⟨m, rfl⟩ := hLeven; rw [show (m + m) / 2 = m by omega]; push_cast; ring
  have hcard_fha : ∀ r ∈ R', (firstHalfAlice strat.schedule off L r.val).card = L / 2 := fun r hr =>
    firstHalfAlice_card strat.schedule off L K hLeven hL hK (Finset.mem_filter.mp hr).1
  -- Step 1: Transfer from World 1 to World 0 for every `(r, tStar)` via `world1_vs_world0_bob_drop_transfer`:
  have htr_sum :
      (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
          maskExpect ε hε0.le hε1.le (fun e =>
            distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW0 off L r.val e) tStar tBob.val xy))) -
      (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
          maskExpect ε hε0.le hε1.le (fun e =>
            distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy))) ≤
      ((L / 2 : ℕ) : ℝ) * (2 * (R'.card : ℝ) * (binaryEntropy bar_ζ + bar_ζ * ((L / 2 : ℕ) : ℝ))) := by
    have hpt : ∀ r ∈ R', ∀ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        (∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
          maskExpect ε hε0.le hε1.le (fun e =>
            distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW0 off L r.val e) tStar tBob.val xy))) -
        (∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
          maskExpect ε hε0.le hε1.le (fun e =>
            distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy))) ≤
        2 * (binaryEntropy (distExpect P (fun xye => if blockAgreeEvent hK strat r tStar xye then (0 : ℝ) else 1)) +
          distExpect P (fun xye => if blockAgreeEvent hK strat r tStar xye then (0 : ℝ) else 1) * ((L / 2 : ℕ) : ℝ)) :=
      fun r hr tStar htStar => world1_vs_world0_bob_drop_transfer hε0.le hε1.le strat off L K hLeven hL hK r hr tStar htStar
    -- Sum over `S_all = R'.sigma (fun r => firstHalfAlice r)` and apply `binaryEntropy_concaveOn`:
    set S_all : Finset (Σ _ : Fin K, Fin N) := R'.sigma (fun r => firstHalfAlice strat.schedule off L r.val)
    have hS_card : (S_all.card : ℝ) = (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) := by
      rw [Finset.card_sigma, Finset.sum_congr rfl (fun r hr => hcard_fha r hr), Finset.sum_const, smul_eq_mul]
      push_cast; rfl
    have hS_pos : (0 : ℝ) < (S_all.card : ℝ) := by rw [hS_card]; positivity
    let ζFn : (Σ _ : Fin K, Fin N) → ℝ := fun q =>
      distExpect P (fun xye => if blockAgreeEvent hK strat q.1 q.2 xye then (0 : ℝ) else 1)
    have hζ_mem : ∀ q ∈ S_all, 0 ≤ ζFn q ∧ ζFn q ≤ 1 := fun q _ =>
      ⟨(distExpect_const P 0).symm.le.trans (distExpect_mono _ fun _ => by split_ifs <;> norm_num),
       (distExpect_mono _ fun _ => by split_ifs <;> norm_num).trans (distExpect_const P 1).le⟩
    have hbar_eq : bar_ζ = (1 / (S_all.card : ℝ)) * ∑ q ∈ S_all, ζFn q := by
      dsimp only [bar_ζ, ζFn]; rw [Finset.sum_sigma, ← Finset.mul_sum, ← mul_assoc, hS_card, hL_eq]
      congr 1; field_simp [hK'_r.ne', hL_r.ne']
    have hj := binaryEntropy_concaveOn.le_map_sum (t := S_all)
      (w := fun _ => (1 : ℝ) / (S_all.card : ℝ)) (p := ζFn)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hS_pos.ne'])
      hζ_mem
    simp only [smul_eq_mul] at hj
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hbar_eq] at hj
    have hsum_le :
        (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            maskExpect ε hε0.le hε1.le (fun e =>
              distExpect (treeLaw T) (fun xy =>
                bobNewEntropyDrop strat (maskW0 off L r.val e) tStar tBob.val xy))) -
        (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            maskExpect ε hε0.le hε1.le (fun e =>
              distExpect (treeLaw T) (fun xy =>
                bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy))) ≤
        ∑ q ∈ S_all, (2 * (binaryEntropy (ζFn q) + ζFn q * ((L / 2 : ℕ) : ℝ))) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_sigma]
      apply Finset.sum_le_sum; intro r hr
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun tStar htStar => hpt r hr tStar htStar
    have hrhs_eq : ∑ q ∈ S_all, (2 * (binaryEntropy (ζFn q) + ζFn q * ((L / 2 : ℕ) : ℝ))) =
        2 * (∑ q ∈ S_all, binaryEntropy (ζFn q)) + 2 * (S_all.card : ℝ) * bar_ζ * ((L / 2 : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hbar_eq]
      field_simp [hS_pos.ne']
    have hbin_le : ∑ q ∈ S_all, binaryEntropy (ζFn q) ≤ (S_all.card : ℝ) * binaryEntropy bar_ζ := by
      have hmul := mul_le_mul_of_nonneg_left hj hS_pos.le
      rw [← mul_assoc, mul_one_div_cancel hS_pos.ne', one_mul] at hmul; exact hmul
    rw [hS_card] at hrhs_eq hbin_le
    linarith [hsum_le, hrhs_eq, hbin_le]
  -- Step 2: Telescope World 0 and subtract the old-bits bound!
  have hW0_split :
      (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
          maskExpect ε hε0.le hε1.le (fun e =>
            distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW0 off L r.val e) tStar tBob.val xy))) =
      ((L / 2 : ℕ) : ℝ) * (∑ r ∈ R', maskExpect ε hε0.le hε1.le (fun e =>
        distExpect (treeLaw T) (fun xy =>
          ∑ k : Fin T, if k.val % 2 = 1 then
            bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
            bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
          else 0))) -
      (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val < cutIdx strat (maskW0 off L r.val e) tStar xy ∧ k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r hr
    rw [← hcard_fha r hr, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro tStar _
    rw [← maskExpect_sum, ← maskExpect_sub]
    congr 1; funext e
    have huner : ∀ t : Fin N, inSecondHalf off L r.val t → maskW0 off L r.val e t = false := fun t ht => by
      unfold maskW0; exact ite_eq_left (by unfold inSecondHalf at ht; unfold inBlock; omega)
    rw [sum_secondHalfBob_bobNewEntropyDrop_eq_telesc strat off L K hK r (maskW0 off L r.val e) tStar huner, ← distExpect_sub]
    congr 1; funext xy; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _
    by_cases hk : k.val % 2 = 1
    · by_cases hlt : k.val < cutIdx strat (maskW0 off L r.val e) tStar xy
      · have hge : ¬ cutIdx strat (maskW0 off L r.val e) tStar xy ≤ k.val := by omega
        simp only [hk, hlt, hge, and_true, false_and, ↓reduceIte, sub_self]
      · have hge : cutIdx strat (maskW0 off L r.val e) tStar xy ≤ k.val := by omega
        simp only [hk, hlt, hge, and_self, false_and, ↓reduceIte, sub_zero]
    · simp [hk]
  -- Step 3: Bound the old-bits sum via `maskW0_expect_le` + `old_bits_drop_sum_fixed_le`!
  have hold_le :
      (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val < cutIdx strat (maskW0 off L r.val e) tStar xy ∧ k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0))) ≤
      ((L / 2 : ℕ) : ℝ) * ((1 / (1 - ε) ^ (2 * L)) * (theta0 * ((T : ℝ) / 2))) := by
    have hpow_pos : 0 < (1 - ε) ^ (2 * L) := pow_pos (by linarith) _
    -- Enumerate `firstHalfAlice r` by `j : Fin (L / 2)` for each `r ∈ R'`:
    have henum : ∀ r ∈ R', ∃ f : Fin (L / 2) ≃ {t : Fin N // t ∈ firstHalfAlice strat.schedule off L r.val}, True :=
      fun r hr => ⟨(Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hcard_fha r hr])).symm, trivial⟩
    have hN_pos : 0 < N := by
      have hK_pos : 0 < K := by
        by_contra h0; push Not at h0
        have hK0 : K = 0 := by omega
        subst hK0
        obtain ⟨r, _⟩ := Finset.card_pos.mp hK'_pos
        exact Fin.elim0 r
      have : 2 * L * 1 ≤ 2 * L * K := Nat.mul_le_mul_left _ hK_pos
      omega
    let tStarAt : Fin K → Fin (L / 2) → Fin N := fun r j =>
      if hr : r ∈ R' then ((henum r hr).choose j).1 else ⟨0, hN_pos⟩
    have hrew : ∀ r ∈ R',
        (∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          maskExpect ε hε0.le hε1.le (fun e =>
            distExpect (treeLaw T) (fun xy =>
              ∑ k : Fin T, if k.val < cutIdx strat (maskW0 off L r.val e) tStar xy ∧ k.val % 2 = 1 then
                bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                  ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                  (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
                bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                  ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                  (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
              else 0))) =
        ∑ j : Fin (L / 2),
          maskExpect ε hε0.le hε1.le (fun e =>
            distExpect (treeLaw T) (fun xy =>
              ∑ k : Fin T, if k.val < cutIdx strat (maskW0 off L r.val e) (tStarAt r j) xy ∧ k.val % 2 = 1 then
                bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                  ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                  (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
                bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                  ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                  (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
              else 0)) := by
      intro r hr; set eqv := (henum r hr).choose
      rw [← Finset.sum_attach (firstHalfAlice strat.schedule off L r.val)]
      refine (Equiv.sum_comp eqv (fun x : {t : Fin N // t ∈ firstHalfAlice strat.schedule off L r.val} =>
        maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val < cutIdx strat (maskW0 off L r.val e) x.1 xy ∧ k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0)))).symm.trans ?_
      apply Finset.sum_congr rfl; intro j _
      have hts : tStarAt r j = (eqv j).1 := by dsimp only [tStarAt, eqv]; exact dite_eq_left hr
      simp only [hts]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hper_j : ∀ j : Fin (L / 2),
        (∑ r ∈ R', maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val < cutIdx strat (maskW0 off L r.val e) (tStarAt r j) xy ∧ k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0))) ≤
        (1 / (1 - ε) ^ (2 * L)) * (theta0 * ((T : ℝ) / 2)) := by
      intro j
      rw [show (1 / (1 - ε) ^ (2 * L)) * (theta0 * ((T : ℝ) / 2)) = (theta0 * ((T : ℝ) / 2)) / (1 - ε) ^ (2 * L) by ring]
      rw [le_div_iff₀ hpow_pos, Finset.sum_mul]
      have hstep1 : ∑ r ∈ R', maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val < cutIdx strat (maskW0 off L r.val e) (tStarAt r j) xy ∧ k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0)) * (1 - ε) ^ (2 * L) ≤
        ∑ r ∈ R', maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val < cutIdx strat e (tStarAt r j) xy ∧ k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy)
            else 0)) := by
        apply Finset.sum_le_sum; intro r hr
        rw [mul_comm]
        have hb_le : blockStart off L r.val + 2 * L ≤ N := by
          unfold blockStart; have := r.isLt
          calc off + 2 * L * r.val + 2 * L = off + 2 * L * (r.val + 1) := by ring
            _ ≤ off + 2 * L * K := Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
            _ ≤ N := hK
        exact maskW0_expect_le hε0.le hε1.le off L r.val hb_le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val < cutIdx strat e (tStarAt r j) xy ∧ k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy)
            else 0)) (fun e => by
          -- Non-negativity of old-bits drop for each `e`:
          rw [distExpect_sum]; apply Finset.sum_nonneg; intro k _
          by_cases hk : k.val % 2 = 1
          · simp only [hk, and_true]
            have ht_lt : (tStarAt r j).val < blockStart off L r.val + L := by
              dsimp only [tStarAt]; rw [dite_eq_left hr]
              have hm := (Finset.mem_filter.mp ((henum r hr).choose j).2).2.1
              unfold inFirstHalf at hm; exact hm.2
            -- `{k < cutIdx strat e (tStarAt r j) xy}` is `(prefix k, transcriptBefore c_r)`-measurable!
            let Ek : (Fin k.val → Bool) → (DeliveredBefore e (blockStart off L r.val + L) → Bool) → Prop :=
              fun vk π => ∃ xy, (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = vk ∧
                transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy = π ∧
                k.val < cutIdx strat e (tStarAt r j) xy
            have hEk_iff : ∀ xy, Ek ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                  (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) ↔
                k.val < cutIdx strat e (tStarAt r j) xy := by
              intro xy; constructor
              · rintro ⟨xy', hv', hπ', hlt'⟩
                unfold cutIdx at hlt' ⊢; dsimp only at hlt' ⊢
                set S1 := Finset.univ.filter fun m : Fin T => m.val % 2 = 1 ∧ (tStarAt r j).val < hitLowSlot (strat.noiseless e) m xy'
                set S2 := Finset.univ.filter fun m : Fin T => m.val % 2 = 1 ∧ (tStarAt r j).val < hitLowSlot (strat.noiseless e) m xy
                split_ifs with hne2
                · by_contra hle2; push Not at hle2
                  set m2 := S2.min' hne2
                  have hm2 := Finset.mem_filter.mp (Finset.min'_mem S2 hne2)
                  have hv_m2 : (treeProtocol T).prefix xy'.1 xy'.2 m2.val m2.isLt.le =
                               (treeProtocol T).prefix xy.1 xy.2 m2.val m2.isLt.le := by
                    funext i; have hi : i.val < k.val := lt_of_lt_of_le i.isLt hle2
                    have h1 := ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl ⟨i.val, hi⟩).symm
                    have h2 := ((treeProtocol T).prefix_castLE xy.1 xy.2 k.isLt.le le_rfl ⟨i.val, hi⟩).symm
                    have h3 := (treeProtocol T).prefix_castLE xy'.1 xy'.2 m2.isLt.le le_rfl i
                    have h4 := (treeProtocol T).prefix_castLE xy.1 xy.2 m2.isLt.le le_rfl i
                    rw [← h3, ← h4]; exact h1.symm.trans ((congrFun hv' ⟨i.val, hi⟩).trans h2)
                  have hts_le : (tStarAt r j).val ≤ N := (tStarAt r j).isLt.le
                  have hm2_in1 : m2 ∈ S1 := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2.2.1, ?_⟩
                    rw [lt_hitLowSlot_iff _ _ _ hts_le]
                    have h2 := (lt_hitLowSlot_iff (strat.noiseless e) m2 xy hts_le).mp hm2.2.2
                    intro u hu
                    have hπu : transcriptBefore (strat.noiseless e) u xy' = transcriptBefore (strat.noiseless e) u xy := by
                      funext d; exact congrFun hπ' ⟨d.1, lt_of_lt_of_le d.2 (le_trans hu ht_lt.le)⟩
                    rw [hv_m2, hπu]; exact h2 u hu
                  split_ifs at hlt' with hne1
                  · have hmin1 := Finset.min'_le S1 m2 hm2_in1; omega
                  · exact hne1 ⟨m2, hm2_in1⟩
                · omega
              · intro hlt; exact ⟨xy, rfl, rfl, hlt⟩
            have hsup := bitCondEntropy_supermartingale_interval (strat.noiseless e) k
              (blockStart off L r.val + L) (blockStart off L r.val + 2 * L) (by omega) Ek
            refine le_of_le_of_eq hsup (congrArg (distExpect (treeLaw T)) (funext fun xy => ?_))
            by_cases hE : k.val < cutIdx strat e (tStarAt r j) xy <;> simp only [hEk_iff xy, hE, ↓reduceIte]
          · simp only [hk, and_false, ↓reduceIte]; rw [distExpect_const])
      refine hstep1.trans ?_
      rw [← maskExpect_sum hε0.le hε1.le]
      refine (maskExpect_mono fun e => ?_).trans (maskExpect_const _).le
      apply old_bits_drop_sum_fixed_le hTev strat off L K hK e R' (fun r => tStarAt r j)
      intro r hr; dsimp only [tStarAt]; rw [dite_eq_left hr]
      have hm := (Finset.mem_filter.mp ((henum r hr).choose j).2).2.1
      unfold inFirstHalf at hm; exact hm.2
    refine (Finset.sum_le_sum fun j _ => hper_j j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
