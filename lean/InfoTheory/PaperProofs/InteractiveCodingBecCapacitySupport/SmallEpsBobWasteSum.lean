import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsBobWaste

/-!
# Bob Off-Path Waste Single-Slot Lower Bound (Theorem 3, eq. (505))

Summing `subtreeDeficitY_step_ge_sum_delta` over all unerased Bob slots and Alice-owned levels
yields equation (505) of `main.tex`:
`W_B(e) ≥ ∑_{t : s_t = B, e_t = 0} ∑_{k odd} E[(∑_{m < k, m even} Q_m(t)) * δ_{k, t}]`.
-/

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- `bitMinProb` is nonnegative. -/
theorem bitMinProb_nonneg {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (t : ℕ) (xy : TreeInput T 0 × TreeInput T 1) :
    0 ≤ bitMinProb s m t xy := by
  unfold bitMinProb bitCondProb
  refine le_min (ProbDist.nonneg _ _) ?_
  have hle : (condDist ((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 m,
       ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s t xy')))
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy)).pmf true ≤ 1 := by
    have hsum := (condDist ((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 m,
       ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s t xy')))
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy)).sum_one
    have hnn := (condDist ((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 m,
       ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s t xy')))
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy)).nonneg false
    rw [Fintype.sum_bool] at hsum; linarith
  linarith

/-- `bitMinProb ≤ 1 / 2`. -/
theorem bitMinProb_le_half {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (t : ℕ) (xy : TreeInput T 0 × TreeInput T 1) :
    bitMinProb s m t xy ≤ 1 / 2 := by
  unfold bitMinProb
  by_cases h : bitCondProb s m t ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s t xy) ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

/-- Law of total expectation for `treeLaw T` conditioned on any finite-valued observable `g`. -/
theorem treeLaw_total_expect {T : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    (g : TreeInput T 0 × TreeInput T 1 → γ) (f : TreeInput T 0 × TreeInput T 1 → ℝ) :
    distExpect (treeLaw T) f =
    ∑ vp : γ, ((treeLaw T).map g).pmf vp *
      distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) f := by
  unfold distExpect
  trans (∑ vp : γ, ∑ xy : TreeInput T 0 × TreeInput T 1, if g xy = vp then (treeLaw T).pmf xy * f xy else 0)
  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro xy _
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · apply Finset.sum_congr rfl; intro vp _
    by_cases hpos : 0 < ((treeLaw T).map g).pmf vp
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xy _
      rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd]
      have hnum : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, vp) =
          if g xy = vp then (treeLaw T).pmf xy else 0 := by
        simp only [ProbDist.map]
        trans (∑ xy' : TreeInput T 0 × TreeInput T 1,
            if xy' = xy then (if g xy = vp then (treeLaw T).pmf xy else 0) else 0)
        · apply Finset.sum_congr rfl; intro xy' _
          by_cases h1 : xy' = xy
          · subst h1; by_cases h2 : g xy' = vp <;> simp [h2]
          · have hne : (xy', g xy') ≠ (xy, vp) := fun hh => h1 (congrArg Prod.fst hh)
            simp [h1, hne]
        · simp
      rw [hnum, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
      split_ifs <;> ring
    · have h0 : ((treeLaw T).map g).pmf vp = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
      rw [h0, zero_mul]; apply Finset.sum_eq_zero; intro xy _
      split_ifs with hgv
      · have hxy0 : (treeLaw T).pmf xy = 0 := by
          have hle := Finset.single_le_sum (f := fun xy' => if g xy' = vp then (treeLaw T).pmf xy' else 0)
            (fun xy' _ => by split_ifs; exact (treeLaw T).nonneg _; exact le_rfl) (Finset.mem_univ xy)
          rw [if_pos hgv] at hle
          have hmap : ((treeLaw T).map g).pmf vp = ∑ xy', if g xy' = vp then (treeLaw T).pmf xy' else 0 := by
            simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xy' _; split_ifs <;> rfl
          linarith [(treeLaw T).nonneg xy]
        rw [hxy0, zero_mul]
      · rfl

/-- Support of `condDist ((treeLaw T).map fun xy => (xy, g xy)) vp` lies in `{xy | g xy = vp}`. -/
theorem condDist_treeLaw_support {T : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    (g : TreeInput T 0 × TreeInput T 1 → γ) (vp : γ)
    (hpos : 0 < ((treeLaw T).map g).pmf vp) (xy : TreeInput T 0 × TreeInput T 1)
    (hne : (condDist ((treeLaw T).map fun xy' => (xy', g xy')) vp).pmf xy ≠ 0) :
    g xy = vp := by
  by_contra hnw; apply hne
  rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos)]
  have hnum : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, vp) = 0 := by
    simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy' _; split_ifs with h
    · exfalso; have h1 : xy' = xy := congrArg Prod.fst h; subst h1; exact hnw (congrArg Prod.snd h)
    · rfl
  rw [hnum, zero_div]

/-- `deltaBit` has nonnegative expectation on any fiber `(V_{k-1}, Π_{<t}) = (vk, π)`. -/
theorem deltaBit_expect_nonneg_on_fiber {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (t : ℕ)
    (vk : Fin k.val → Bool) (π : DeliveredBefore mask t → Bool)
    (hpos : 0 < ((treeLaw T).map fun xy => ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s t xy)).pmf (vk, π)) :
    0 ≤ distExpect (condDist ((treeLaw T).map fun xy =>
      (xy, ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s t xy))) (vk, π))
      (fun xy => deltaBit s k t xy) := by
  let g : TreeInput T 0 × TreeInput T 1 → (Fin k.val → Bool) × (DeliveredBefore mask t → Bool) :=
    fun xy => ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s t xy)
  have hsm := bitCondEntropy_supermartingale s k (Nat.le_succ t) (fun v' π' => v' = vk ∧ π' = π)
  have hdiff_nn : 0 ≤ distExpect (treeLaw T) (fun xy => if g xy = (vk, π) then deltaBit s k t xy else 0) := by
    have heq : (fun xy => if g xy = (vk, π) then deltaBit s k t xy else 0) =
        fun xy => (if (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = vk ∧ transcriptBefore s t xy = π then
            bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy) else 0) -
          (if (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = vk ∧ transcriptBefore s t xy = π then
            bitCondEntropy s k (t + 1) ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (t + 1) xy) else 0) := by
      funext xy; unfold deltaBit; dsimp only [g]
      by_cases h : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = vk ∧ transcriptBefore s t xy = π
      · rw [if_pos (Prod.ext h.1 h.2), if_pos h, if_pos h]
      · rw [if_neg (fun hh => h ⟨(Prod.ext_iff.mp hh).1, (Prod.ext_iff.mp hh).2⟩), if_neg h, if_neg h, sub_zero]
    rw [heq, distExpect_sub]
    have hsm' : distExpect (treeLaw T) (fun xy => if (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = vk ∧ transcriptBefore s t xy = π then
        bitCondEntropy s k (t + 1) ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (t + 1) xy) else 0) ≤
        distExpect (treeLaw T) (fun xy => if (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = vk ∧ transcriptBefore s t xy = π then
        bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy) else 0) := by
      refine le_trans (le_of_eq ?_) (hsm.trans (le_of_eq ?_))
      · unfold distExpect; apply Finset.sum_congr rfl; intro xy _; dsimp only; split_ifs <;> rfl
      · unfold distExpect; apply Finset.sum_congr rfl; intro xy _; dsimp only; split_ifs <;> rfl
    linarith
  have hmul : ((treeLaw T).map g).pmf (vk, π) *
      distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) (vk, π)) (fun xy => deltaBit s k t xy) =
      distExpect (treeLaw T) (fun xy => if g xy = (vk, π) then deltaBit s k t xy else 0) := by
    unfold distExpect; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xy _
    rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd]
    have hnum : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, (vk, π)) =
        if g xy = (vk, π) then (treeLaw T).pmf xy else 0 := by
      simp only [ProbDist.map]
      trans (∑ xy' : TreeInput T 0 × TreeInput T 1,
          if xy' = xy then (if g xy = (vk, π) then (treeLaw T).pmf xy else 0) else 0)
      · apply Finset.sum_congr rfl; intro xy' _
        by_cases h1 : xy' = xy
        · subst h1; by_cases h2 : g xy' = (vk, π)
          · have hp : (xy', g xy') = (xy', (vk, π)) := Prod.ext rfl h2
            rw [if_pos hp, if_pos rfl, if_pos h2]
          · have hp : (xy', g xy') ≠ (xy', (vk, π)) := fun hh => h2 (congrArg Prod.snd hh)
            rw [if_neg hp, if_pos rfl, if_neg h2]
        · rw [if_neg (fun hh => h1 (congrArg Prod.fst hh)), if_neg h1]
      · simp
    rw [hnum, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
    by_cases h : g xy = (vk, π) <;> simp [h]
  exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hdiff_nn) hpos

/-- **Single-slot Bob off-path waste lower bound (`main.tex` eq. (505)).**
For any fixed erasure mask `mask` and noiseless strategy `s`,
`∑_{t : mask t = false, s_t = B} ∑_{k odd} E[(∑_{m < k, m even} Q_m(t)) · δ_{k, t}] ≤ offPathWasteB s`. -/
theorem bob_waste_single_slot_lower {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) :
    ∑ t : Fin N, (if ht : mask t = false then
      if s.schedule ⟨t, ht⟩ = true then
        ∑ k : Fin T, if k.val % 2 = 1 then
          distExpect (treeLaw T) (fun xy =>
            (∑ m : Fin T, if m.val < k.val ∧ m.val % 2 = 0 then
              bitMinProb s m t.val xy else 0) * deltaBit s k t.val xy)
        else 0
      else 0 else 0) ≤ offPathWasteB s := by
  have hper_m : ∀ (m : Fin T) (hm : m.val % 2 = 0),
      ∑ t : Fin N, (if ht : mask t = false then
        if s.schedule ⟨t, ht⟩ = true then
          ∑ k : Fin T, if m.val < k.val ∧ k.val % 2 = 1 then
            distExpect (treeLaw T) (fun xy => bitMinProb s m t.val xy * deltaBit s k t.val xy)
          else 0
        else 0 else 0) ≤
      distExpect (treeLaw T) (fun xy =>
        subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) N
          ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s N xy)) := by
    intro m hm
    let F : ℕ → ℝ := fun u => distExpect (treeLaw T) (fun xy =>
      subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) u
        ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s u xy))
    have hF0 : F 0 = 0 := by
      dsimp only [F]; simp only [subtreeDeficitY_zero, distExpect_const]
    have htelesc : F N = ∑ t : Fin N, (F (t.val + 1) - F t.val) := by
      have hgen : ∀ n : ℕ, F n - F 0 = ∑ i : Fin n, (F (i.val + 1) - F i.val) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, Fin.coe_castSucc]
          rw [← ih]; ring
      have hN := hgen N; rw [hF0, sub_zero] at hN; exact hN
    change _ ≤ F N; rw [htelesc]
    apply Finset.sum_le_sum; intro t _
    by_cases ht : mask t = false
    · rw [dif_pos ht]
      by_cases hB : s.schedule ⟨t, ht⟩ = true
      · rw [if_pos hB]
        let g : TreeInput T 0 × TreeInput T 1 → (Fin m.val → Bool) × (DeliveredBefore mask t.val → Bool) :=
          fun xy => ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t.val xy)
        have hFdiff : F (t.val + 1) - F t.val =
            ∑ vp : (Fin m.val → Bool) × (DeliveredBefore mask t.val → Bool),
              ((treeLaw T).map g).pmf vp *
                distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) (fun xy =>
                  subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) (t.val + 1)
                    vp.1 (transcriptBefore s (t.val + 1) xy) -
                  subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t.val vp.1 vp.2) := by
          dsimp only [F]; rw [← distExpect_sub, treeLaw_total_expect g]
          apply Finset.sum_congr rfl; intro vp _
          by_cases hpos : 0 < ((treeLaw T).map g).pmf vp
          · apply congrArg (((treeLaw T).map g).pmf vp * ·)
            unfold distExpect; apply Finset.sum_congr rfl; intro xy _
            by_cases h0 : (condDist ((treeLaw T).map fun xy' => (xy', g xy')) vp).pmf xy = 0
            · simp [h0]
            · have hgv := condDist_treeLaw_support g vp hpos xy h0
              rw [← (Prod.ext_iff.mp hgv).1, ← (Prod.ext_iff.mp hgv).2]
          · have h0 : ((treeLaw T).map g).pmf vp = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
            simp [h0]
        rw [hFdiff]
        let qOf : (Fin m.val → Bool) × (DeliveredBefore mask t.val → Bool) → ℝ :=
          fun vp => min (bitCondProb s m t.val vp.1 vp.2) (1 - bitCondProb s m t.val vp.1 vp.2)
        have hlhs_eq : (∑ k : Fin T, if m.val < k.val ∧ k.val % 2 = 1 then
              distExpect (treeLaw T) (fun xy => bitMinProb s m t.val xy * deltaBit s k t.val xy) else 0) =
            ∑ vp : (Fin m.val → Bool) × (DeliveredBefore mask t.val → Bool),
              ((treeLaw T).map g).pmf vp *
                (qOf vp *
                  ∑ k : Fin T, if m.val < k.val ∧ k.val % 2 = 1 then
                    distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) (fun xy => deltaBit s k t.val xy)
                  else 0) := by
          trans (∑ k : Fin T, ∑ vp : (Fin m.val → Bool) × (DeliveredBefore mask t.val → Bool),
              if m.val < k.val ∧ k.val % 2 = 1 then
                ((treeLaw T).map g).pmf vp *
                  (qOf vp *
                    distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) (fun xy => deltaBit s k t.val xy))
              else 0)
          · apply Finset.sum_congr rfl; intro k _
            by_cases hk : m.val < k.val ∧ k.val % 2 = 1
            · rw [if_pos hk, treeLaw_total_expect g]; apply Finset.sum_congr rfl; intro vp _; rw [if_pos hk]
              by_cases hpos : 0 < ((treeLaw T).map g).pmf vp
              · apply congrArg (((treeLaw T).map g).pmf vp * ·)
                rw [← distExpect_const_mul]; unfold distExpect; apply Finset.sum_congr rfl; intro xy _
                by_cases h0 : (condDist ((treeLaw T).map fun xy' => (xy', g xy')) vp).pmf xy = 0
                · simp [h0]
                · have hgv := condDist_treeLaw_support g vp hpos xy h0
                  have h1 : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le = vp.1 := congrArg Prod.fst hgv
                  have h2 : transcriptBefore s t.val xy = vp.2 := congrArg Prod.snd hgv
                  have hbm : bitMinProb s m t.val xy = qOf vp := by
                    unfold bitMinProb; dsimp only [qOf]; rw [h1, h2]
                  dsimp only; rw [hbm]
              · have h0 : ((treeLaw T).map g).pmf vp = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
                simp [h0]
            · rw [if_neg hk]; symm; apply Finset.sum_eq_zero; intro vp _; rw [if_neg hk]
          · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro vp _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
            split_ifs <;> ring
        rw [hlhs_eq]; apply Finset.sum_le_sum; intro vp _
        by_cases hpos : 0 < ((treeLaw T).map g).pmf vp
        · apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
          have hstep := subtreeDeficitY_step_ge_sum_delta s m hm t ht hB vp.1 vp.2 hpos
          have hrat := subtreeDeficitY_step_ratio s m hm (Nat.le_succ t.val)
            (fun d hd1 hd2 => by
              have hd_eq : d = ⟨t, ht⟩ := Subtype.ext (Fin.ext (by dsimp only; omega))
              rw [hd_eq]; exact hB) vp.1 vp.2 hpos
          obtain ⟨xy0, hxy0⟩ : ∃ xy0, g xy0 = vp := by
            by_contra hno; push_neg at hno
            have h0 : ((treeLaw T).map g).pmf vp = 0 := by
              simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy _; simp [hno xy]
            linarith
          have hq_eq : qOf vp = bitMinProb s m t.val xy0 := by
            have h1 : (treeProtocol T).prefix xy0.1 xy0.2 m.val m.isLt.le = vp.1 := congrArg Prod.fst hxy0
            have h2 : transcriptBefore s t.val xy0 = vp.2 := congrArg Prod.snd hxy0
            unfold bitMinProb; dsimp only [qOf]; rw [h1, h2]
          set Q : ℝ := qOf vp
          have hQ0 : 0 ≤ Q := hq_eq ▸ bitMinProb_nonneg s m t.val xy0
          have hQhalf : Q ≤ 1 / 2 := hq_eq ▸ bitMinProb_le_half s m t.val xy0
          have hQ_le_rat : Q ≤ Q / (1 - Q) := by
            rw [le_div_iff₀ (by linarith)]; nlinarith
          have hsum_eq : (∑ k : Fin T, if m.val < k.val ∧ k.val % 2 = 1 then
                distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) (fun xy => deltaBit s k t.val xy)
              else 0) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
                distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) (fun xy => deltaBit s k t.val xy) := by
            rw [Finset.sum_filter]
          rw [hsum_eq]
          calc Q * (∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
                distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) (fun xy => deltaBit s k t.val xy))
              ≤ Q * distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) (fun xy =>
                  subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) (t.val + 1) vp.1 (transcriptBefore s (t.val + 1) xy) -
                  subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) t.val vp.1 vp.2) :=
                mul_le_mul_of_nonneg_left hstep hQ0
            _ ≤ (Q / (1 - Q)) * distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) (fun xy =>
                  subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) (t.val + 1) vp.1 (transcriptBefore s (t.val + 1) xy) -
                  subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) t.val vp.1 vp.2) :=
                mul_le_mul_of_nonneg_right hQ_le_rat hrat.1
            _ ≤ _ := hrat.2.2
        · have h0 : ((treeLaw T).map g).pmf vp = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
          simp [h0]
      · rw [if_neg hB]
        have hA : s.schedule ⟨t, ht⟩ = false := Bool.eq_false_iff.mpr hB
        have hinv : F (t.val + 1) = F t.val := by
          dsimp only [F]; unfold distExpect; apply Finset.sum_congr rfl; intro xy _
          apply congrArg ((treeLaw T).pmf xy * ·)
          exact subtreeDeficitY_invariant_alice_segment s m (!((treeProtocol T).transcript xy.1 xy.2 m))
            (Nat.le_succ t.val) (fun d hd1 hd2 => by
              have hd_eq : d = ⟨t, ht⟩ := Subtype.ext (Fin.ext (by dsimp only; omega))
              rw [hd_eq]; exact hA) xy
        linarith
    · rw [dif_neg ht]
      have hinv : F (t.val + 1) = F t.val := by
        dsimp only [F]; unfold distExpect; apply Finset.sum_congr rfl; intro xy _
        apply congrArg ((treeLaw T).pmf xy * ·)
        exact subtreeDeficitY_invariant_alice_segment s m (!((treeProtocol T).transcript xy.1 xy.2 m))
          (Nat.le_succ t.val) (fun d hd1 hd2 => by
            have hd_eq : d.val = t := Fin.ext (by omega)
            exfalso; exact ht (hd_eq ▸ d.2)) xy
      linarith
  have hsum_m := Finset.sum_le_sum (s := (Finset.univ : Finset {m : Fin T // m.val % 2 = 0}))
    fun m _ => hper_m m.1 m.2
  refine le_trans (le_of_eq ?_) hsum_m
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
  by_cases ht : mask t = false
  · rw [dif_pos ht]
    by_cases hB : s.schedule ⟨t, ht⟩ = true
    · rw [if_pos hB]
      have hinner : ∀ m : {m : Fin T // m.val % 2 = 0},
          (if ht' : mask t = false then
            if s.schedule ⟨t, ht'⟩ = true then
              ∑ k : Fin T, if m.1.val < k.val ∧ k.val % 2 = 1 then
                distExpect (treeLaw T) (fun xy => bitMinProb s m.1 t.val xy * deltaBit s k t.val xy)
              else 0
            else 0 else 0) =
          ∑ k : Fin T, if m.1.val < k.val ∧ k.val % 2 = 1 then
            distExpect (treeLaw T) (fun xy => bitMinProb s m.1 t.val xy * deltaBit s k t.val xy)
          else 0 := fun m => by rw [dif_pos ht, if_pos hB]
      simp_rw [hinner]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val % 2 = 1
      · rw [if_pos hk]
        simp_rw [Finset.sum_mul, distExpect_finset_sum]
        rw [show (∑ x : {m : Fin T // m.val % 2 = 0},
              if x.1.val < k.val ∧ k.val % 2 = 1 then
                distExpect (treeLaw T) (fun xy => bitMinProb s x.1 t.val xy * deltaBit s k t.val xy) else 0) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin T => m.val % 2 = 0),
              if m.val < k.val ∧ k.val % 2 = 1 then
                distExpect (treeLaw T) (fun xy => bitMinProb s m t.val xy * deltaBit s k t.val xy) else 0 by
          refine Finset.sum_bij (fun m _ => m.1) (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
            (fun m1 _ m2 _ h => Subtype.ext h)
            (fun m hm => ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)]
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro m _
        by_cases hm : m.val % 2 = 0
        · rw [if_pos hm]
          by_cases hlt : m.val < k.val
          · simp [hm, hlt, hk]
          · simp [hm, hlt, distExpect_const]
        · simp [hm, distExpect_const]
      · rw [if_neg hk]; symm; apply Finset.sum_eq_zero; intro m _; simp [hk]
    · rw [if_neg hB]; symm; apply Finset.sum_eq_zero; intro m _; rw [dif_pos ht, if_neg hB]
  · rw [dif_neg ht]; symm; apply Finset.sum_eq_zero; intro m _; rw [dif_neg ht]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
