import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsBobMinority

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Theorem 3, Step 3a: World-1 vs. World-0 Bob Entropy Drop Transfer (`main.tex` line 522) -/

/-- Linearity of `distExpect` over finite sums. -/
theorem distExpect_sum {Ω ι : Type*} [Fintype Ω] (P : ProbDist Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    distExpect P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, distExpect P (f i) := by
  unfold distExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- Linearity of `maskExpect` over finite sums. -/
theorem maskExpect_sum {N : ℕ} {ι : Type*} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (s : Finset ι) (f : ι → (Fin N → Bool) → ℝ) :
    maskExpect ε hε hε' (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, maskExpect ε hε hε' (f i) :=
  distExpect_sum _ s f

/-- Generalization of `condEntropy_transfer_bits` where BOTH the `m`-bit variable `(U0, U1)` and
the conditioning variable `(W0, W1)` agree on an event `D` of failure probability `ζ`. -/
theorem condEntropy_transfer_bits_both {ω β : Type*} [Fintype ω] [Fintype β] {m : ℕ}
    (P : ProbDist ω) (U0 U1 : ω → (Fin m → Bool)) (W0 W1 : ω → β) (D : ω → Prop)
    (hagreeU : ∀ x, D x → U1 x = U0 x) (hagreeW : ∀ x, D x → W1 x = W0 x) :
    let ζ := distExpect P (fun x => if D x then (0 : ℝ) else 1)
    condEntropy (P.map fun x => (U0 x, W0 x)) - condEntropy (P.map fun x => (U1 x, W1 x)) ≤
      binaryEntropy ζ + ζ * (m : ℝ) := by
  intro ζ
  let F : ω → Bool := fun x => decide (¬ D x)
  have hζ_eq : (P.map F).pmf true = ζ := by
    simp only [ProbDist.map, ζ, distExpect, F]
    apply Finset.sum_congr rfl; intro x _; by_cases h : D x <;> simp [h]
  have hstep1 : condEntropy (P.map fun x => (U0 x, W0 x)) ≤
      condEntropy (P.map fun x => (U0 x, (F x, W0 x))) + binaryEntropy ζ := by
    have hch1 := condEntropy_pair (P.map fun x => (U0 x, (F x, W0 x)))
    have hch2 := condEntropy_pair (P.map fun x => (F x, (U0 x, W0 x)))
    have hsw := condEntropy_map_equiv_fst (P.map fun x => ((U0 x, F x), W0 x)) (Equiv.prodComm _ _)
    simp_rw [probDist_map_map] at hch1 hch2 hsw
    dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hch1 hch2 hsw
    have hnn := Bridge.condEntropy_nonneg (P.map fun x => (F x, (U0 x, W0 x)))
    have hHF : condEntropy (P.map fun x => (F x, W0 x)) ≤ binaryEntropy ζ := by
      have hdrop := condEntropy_conditioning_le (P.map fun x => (F x, (W0 x, ())))
      simp_rw [probDist_map_map] at hdrop
      dsimp only [Function.comp_def] at hdrop
      have heqv := condEntropy_map_equiv_snd (P.map fun x => (F x, (W0 x, ()))) (Equiv.prodPUnit _)
      rw [probDist_map_map] at heqv
      have hunit : condEntropy (P.map fun x => (F x, ())) = shannonEntropy (P.map F) := by
        have hprod : (P.map fun x => (F x, ())) = (P.map F).prod (ProbDist.uniform : ProbDist Unit) := by
          apply probDist_eq_of_pmf'; intro ⟨b, ⟨⟩⟩
          simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_unit, Nat.cast_one, div_one, mul_one]
          apply Finset.sum_congr rfl; intro x _; simp
        rw [hprod, condEntropy_prod]
      rw [← heqv] at hdrop; rw [hunit, shannonEntropy_bool, hζ_eq] at hdrop; exact hdrop
    linarith
  have hstep2 : condEntropy (P.map fun x => (U1 x, (F x, W1 x))) ≤
      condEntropy (P.map fun x => (U1 x, W1 x)) := by
    have h := condEntropy_map_snd_le (P.map fun x => (U1 x, (F x, W1 x))) Prod.snd
    rw [probDist_map_map] at h; exact h
  have hstep3 : condEntropy (P.map fun x => (U0 x, (F x, W0 x))) -
      condEntropy (P.map fun x => (U1 x, (F x, W1 x))) ≤ ζ * (m : ℝ) := by
    rw [condEntropy_eq_expect, condEntropy_eq_expect]
    unfold distExpect
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hfalse_eq : ∑ w : β,
        (P.map fun x => (U0 x, (F x, W0 x))).snd.pmf (false, w) *
          shannonEntropy (condDist (P.map fun x => (U0 x, (F x, W0 x))) (false, w)) =
        ∑ w : β,
        (P.map fun x => (U1 x, (F x, W1 x))).snd.pmf (false, w) *
          shannonEntropy (condDist (P.map fun x => (U1 x, (F x, W1 x))) (false, w)) := by
      apply Finset.sum_congr rfl; intro w _
      have hpmf_eq : ∀ u : Fin m → Bool,
          (P.map fun x => (U0 x, (F x, W0 x))).pmf (u, (false, w)) =
          (P.map fun x => (U1 x, (F x, W1 x))).pmf (u, (false, w)) := by
        intro u; simp only [ProbDist.map]
        apply Finset.sum_congr rfl; intro x _
        by_cases hD : D x
        · by_cases h1 : (U0 x, (F x, W0 x)) = (u, (false, w))
          · have h2 : (U1 x, (F x, W1 x)) = (u, (false, w)) := by
              rw [hagreeU x hD, hagreeW x hD]; exact h1
            rw [ite_eq_left h1, ite_eq_left h2]
          · have h2 : (U1 x, (F x, W1 x)) ≠ (u, (false, w)) := by
              rw [hagreeU x hD, hagreeW x hD]; exact h1
            rw [ite_eq_right h1, ite_eq_right h2]
        · have hF : F x = true := by simp [F, hD]
          have h1 : (U0 x, (F x, W0 x)) ≠ (u, (false, w)) := fun h => by
            have := congrArg (fun p => p.2.1) h; rw [hF] at this; exact Bool.noConfusion this
          have h2 : (U1 x, (F x, W1 x)) ≠ (u, (false, w)) := fun h => by
            have := congrArg (fun p => p.2.1) h; rw [hF] at this; exact Bool.noConfusion this
          rw [ite_eq_right h1, ite_eq_right h2]
      have hsnd_eq : (P.map fun x => (U0 x, (F x, W0 x))).snd.pmf (false, w) =
          (P.map fun x => (U1 x, (F x, W1 x))).snd.pmf (false, w) := by
        simp only [ProbDist.snd]; exact Finset.sum_congr rfl fun u _ => hpmf_eq u
      have hcd_eq : condDist (P.map fun x => (U0 x, (F x, W0 x))) (false, w) =
          condDist (P.map fun x => (U1 x, (F x, W1 x))) (false, w) := by
        apply probDist_eq_of_pmf'; intro u
        by_cases hpos : 0 < (P.map fun x => (U0 x, (F x, W0 x))).snd.pmf (false, w)
        · have hpos1 : 0 < (P.map fun x => (U1 x, (F x, W1 x))).snd.pmf (false, w) := by rwa [← hsnd_eq]
          rw [condDist_pmf _ hpos, condDist_pmf _ hpos1, hpmf_eq, hsnd_eq]
        · have hpos1 : ¬ 0 < (P.map fun x => (U1 x, (F x, W1 x))).snd.pmf (false, w) := by rwa [← hsnd_eq]
          simp only [condDist, hpos, hpos1, ↓reduceDIte]
      rw [hcd_eq, hsnd_eq]
    have htrue_le : ∑ w : β,
        (P.map fun x => (U0 x, (F x, W0 x))).snd.pmf (true, w) *
          shannonEntropy (condDist (P.map fun x => (U0 x, (F x, W0 x))) (true, w)) ≤
        ζ * (m : ℝ) := by
      calc ∑ w : β, _ ≤ ∑ w : β, (P.map fun x => (U0 x, (F x, W0 x))).snd.pmf (true, w) * (m : ℝ) := by
            apply Finset.sum_le_sum; intro w _
            apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
            simpa [Fintype.card_fin] using shannonEntropy_le_card_bits (condDist (P.map fun x => (U0 x, (F x, W0 x))) (true, w))
        _ = (∑ w : β, (P.map fun x => (U0 x, (F x, W0 x))).snd.pmf (true, w)) * (m : ℝ) := by rw [← Finset.sum_mul]
        _ = ζ * (m : ℝ) := by
            congr 1; rw [← hζ_eq, probDist_map_snd]; simp only [ProbDist.map]
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
            by_cases hF : F x = true
            · rw [ite_eq_left hF]
              rw [Finset.sum_eq_single (W0 x)]
              · have heq : (F x, W0 x) = (true, W0 x) := Prod.ext hF rfl
                rw [ite_eq_left heq]
              · intro w _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [ite_eq_right hF]
              apply Finset.sum_eq_zero; intro w _; simp [hF]
    have htrue_nn : 0 ≤ ∑ w : β,
        (P.map fun x => (U1 x, (F x, W1 x))).snd.pmf (true, w) *
          shannonEntropy (condDist (P.map fun x => (U1 x, (F x, W1 x))) (true, w)) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (ProbDist.nonneg _ _) (Bridge.shannonEntropy_nonneg _)
    linarith
  linarith

/-- On an erased slot OR an Alice slot, Bob's conditional entropy `H_k` (`k` odd) does not change:
`deltaBit (strat.noiseless e) k t.val xy = 0`. -/
theorem deltaBit_eq_zero_of_alice_or_erased {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (k : Fin T) (hk : k.val % 2 = 1) (t : Fin N)
    (hslot : e t = true ∨ strat.schedule t = false) (xy : TreeInput T 0 × TreeInput T 1) :
    deltaBit (strat.noiseless e) k t.val xy = 0 := by
  set s := strat.noiseless e
  set v := (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le
  set π0 := transcriptBefore s t.val xy
  set π1 := transcriptBefore s (t.val + 1) xy
  obtain ⟨A0, B0, hrect0⟩ := simultaneous_prefix_finset_rect_bw s k.isLt.le v π0
  obtain ⟨A1, B1, hrect1⟩ := simultaneous_prefix_finset_rect_bw s k.isLt.le v π1
  have hxy0 : xy.1 ∈ A0 ∧ xy.2 ∈ B0 := (hrect0 xy.1 xy.2).mp (Prod.ext rfl rfl)
  have hxy1 : xy.1 ∈ A1 ∧ xy.2 ∈ B1 := (hrect1 xy.1 xy.2).mp (Prod.ext rfl rfl)
  have hA0_ne : A0.Nonempty := ⟨xy.1, hxy0.1⟩
  have hB0_ne : B0.Nonempty := ⟨xy.2, hxy0.2⟩
  have hA1_ne : A1.Nonempty := ⟨xy.1, hxy1.1⟩
  have hB1_ne : B1.Nonempty := ⟨xy.2, hxy1.2⟩
  -- Key: Bob's rectangle factor `B1 = B0`!
  have hB_eq : B1 = B0 := by
    ext y'; constructor
    · intro hy1
      have h1 := (hrect1 xy.1 y').mpr ⟨hxy1.1, hy1⟩
      have hπ0 : transcriptBefore s t.val (xy.1, y') = π0 := by
        funext d
        have hd1 : d.1.1.val < t.val + 1 := Nat.lt_succ_of_lt d.2
        exact congrFun (Prod.ext_iff.mp h1).2 ⟨d.1, hd1⟩
      exact ((hrect0 xy.1 y').mp (Prod.ext (Prod.ext_iff.mp h1).1 hπ0)).2
    · intro hy0
      have h0 := (hrect0 xy.1 y').mpr ⟨hxy0.1, hy0⟩
      have hπ1 : transcriptBefore s (t.val + 1) (xy.1, y') = π1 := by
        funext d
        by_cases hlt : d.1.1.val < t.val
        · exact congrFun (Prod.ext_iff.mp h0).2 ⟨d.1, hlt⟩
        · have hdeq : d.1.1 = t := Fin.ext (by have := d.2; omega)
          rcases hslot with her | halice
          · exfalso; have := d.1.2; rw [hdeq, her] at this; exact Bool.noConfusion this
          · -- Alice's turn at `t`: her message depends only on `(xy.1, transcriptBefore s t.val)`!
            have hstep1 := s.transcript_follows xy.1 y' d.1
            have hstep2 := s.transcript_follows xy.1 xy.2 d.1
            have hsp : s.schedule d.1 = false := by
              change strat.schedule d.1.1 = false; rw [hdeq]; exact halice
            dsimp only [transcriptBefore, π1]
            rw [hstep1, hstep2, hsp]; simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; funext u
            have hu_lt : u.1.1.val < t.val := lt_of_lt_of_eq u.2 (congrArg Fin.val hdeq)
            exact congrFun (Prod.ext_iff.mp h0).2 ⟨u.1, hu_lt⟩
      exact ((hrect1 xy.1 y').mp (Prod.ext (Prod.ext_iff.mp h0).1 hπ1)).2
  -- By `condDist_treeLaw_snd`, `bitCondProb` at `t` and `t + 1` both equal `((uniformOn B0).map ...).pmf true`!
  have hprob_eq : bitCondProb s k t.val v π0 = bitCondProb s k (t.val + 1) v π1 := by
    have hcd0 := condDist_treeLaw_snd s k.val k.isLt.le t.val v π0 A0 B0 hA0_ne hB0_ne hrect0
      (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk⟩, v⟩)
    have hcd1 := condDist_treeLaw_snd s k.val k.isLt.le (t.val + 1) v π1 A1 B1 hA1_ne hB1_ne hrect1
      (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk⟩, v⟩)
    have hmatch : ∀ (u : ℕ) (π : DeliveredBefore e u → Bool) (hxy_u : transcriptBefore s u xy = π),
        bitCondProb s k u v π =
        (condDist ((treeLaw T).map fun xy' =>
          (xy'.2.labels ⟨⟨k, hk⟩, v⟩, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s u xy'))) (v, π)).pmf true := by
      intro u π hxy_u
      unfold bitCondProb
      have hpos : 0 < ((treeLaw T).map fun xy' =>
          ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s u xy')).pmf (v, π) := by
        simp only [ProbDist.map]
        have htl : 0 < (treeLaw T).pmf xy := by simp only [treeLaw, ProbDist.prod, ProbDist.uniform]; positivity
        have hle := Finset.single_le_sum
          (f := fun xy' => if ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s u xy') = (v, π)
            then (treeLaw T).pmf xy' else 0)
          (fun xy' _ => by split_ifs; exact (treeLaw T).nonneg _; exact le_rfl) (Finset.mem_univ xy)
        have hcond : ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s u xy) = (v, π) := Prod.ext rfl hxy_u
        rw [ite_eq_left hcond] at hle; exact lt_of_lt_of_le htl (by convert hle)
      rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos),
          condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd, probDist_map_snd]
      congr 1; simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xy' _
      by_cases hvp : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s u xy') = (v, π)
      · have hv' : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = v := congrArg Prod.fst hvp
        have hlbl : (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.2.labels ⟨⟨k, hk⟩, v⟩ := by
          rw [(treeProtocol T).transcript_step xy'.1 xy'.2 k]
          have heq : (fun i : Fin k.val => (treeProtocol T).transcript xy'.1 xy'.2 (Fin.castLE k.isLt.le i)) = v := by
            funext i; exact ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl i).trans (congrFun hv' i)
          rw [heq]; simp only [treeProtocol, hk, show ¬ k.val % 2 = 0 by omega, ↓reduceIte, ↓reduceDIte]; rfl
        by_cases hc : xy'.2.labels ⟨⟨k, hk⟩, v⟩ = true
        · rw [ite_eq_left (Prod.ext (hlbl.trans hc) hvp), ite_eq_left (Prod.ext hc hvp)]
        · rw [ite_eq_right (fun hh => hc (hlbl.symm.trans (congrArg Prod.fst hh))),
              ite_eq_right (fun hh => hc (congrArg Prod.fst hh))]
      · rw [ite_eq_right (fun hh => hvp (congrArg Prod.snd hh)),
            ite_eq_right (fun hh => hvp (congrArg Prod.snd hh))]
    rw [hmatch t.val π0 rfl, hmatch (t.val + 1) π1 rfl, hcd0, hcd1]
    have hunif : uniformOn B0 hB0_ne = uniformOn B1 hB1_ne := by
      apply probDist_eq_of_pmf'; intro y'; simp only [uniformOn]; subst hB_eq; rfl
    rw [hunif]
  unfold deltaBit
  rw [bitCondEntropy_eq_binaryEntropy, bitCondEntropy_eq_binaryEntropy, hprob_eq]; ring

/-- Telescoping identity for `bobNewEntropyDrop` across `secondHalfBob r` whenever `e` is unerased
on `secondHalfBob r` (holds in both World 0 and World 1!). -/
theorem sum_secondHalfBob_bobNewEntropyDrop_eq_telesc {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hK : off + 2 * L * K ≤ N) (r : Fin K)
    (e : Fin N → Bool) (tStar : Fin N)
    (huner : ∀ t : Fin N, inSecondHalf off L r.val t → e t = false) :
    ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
      distExpect (treeLaw T) (fun xy => bobNewEntropyDrop strat e tStar tBob.val xy) =
    distExpect (treeLaw T) (fun xy =>
      ∑ k : Fin T, if cutIdx strat e tStar xy ≤ k.val ∧ k.val % 2 = 1 then
        bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L)
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) -
        bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + 2 * L)
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy)
      else 0) := by
  have hb_le : blockStart off L r.val + 2 * L ≤ N := by
    unfold blockStart; have := r.isLt
    calc off + 2 * L * r.val + 2 * L = off + 2 * L * (r.val + 1) := by ring
      _ ≤ off + 2 * L * K := Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
      _ ≤ N := hK
  -- Pull `∑ tBob` inside `distExpect`:
  rw [← distExpect_sum]
  congr 1; funext xy
  -- Extend `secondHalfBob` to all slots in `inSecondHalf` (Alice slots contribute 0 by `deltaBit_eq_zero_of_alice_or_erased`)!
  have hext : (∑ tBob ∈ secondHalfBob strat.schedule off L r.val, bobNewEntropyDrop strat e tStar tBob.val xy) =
      ∑ j ∈ Finset.range L, bobNewEntropyDrop strat e tStar (blockStart off L r.val + L + j) xy := by
    trans (∑ t ∈ Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t),
        bobNewEntropyDrop strat e tStar t.val xy)
    · unfold secondHalfBob
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t))
            (fun t => strat.schedule t = true)]
      have h1 : (Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t)).filter (fun t => strat.schedule t = true) =
          Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t ∧ strat.schedule t = true) := by
        ext t; simp [and_comm]
      have h0 : ∑ t ∈ (Finset.univ.filter (fun t : Fin N => inSecondHalf off L r.val t)).filter (fun t => ¬ strat.schedule t = true),
          bobNewEntropyDrop strat e tStar t.val xy = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        have hsF : strat.schedule t = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp ht).2
        unfold bobNewEntropyDrop; apply Finset.sum_eq_zero; intro k _
        split_ifs with hk
        · exact deltaBit_eq_zero_of_alice_or_erased strat e k hk.2 t (Or.inr hsF) xy
        · rfl
      rw [h1, h0, add_zero]
    · apply Finset.sum_bij (fun t ht => t.val - (blockStart off L r.val + L))
      · intro t ht; have h := (Finset.mem_filter.mp ht).2; unfold inSecondHalf at h
        exact Finset.mem_range.mpr (by omega)
      · intro t1 ht1 t2 ht2 hEq
        have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
        unfold inSecondHalf at h1 h2; exact Fin.ext (by omega)
      · intro j hj; have hj' := Finset.mem_range.mp hj
        refine ⟨⟨blockStart off L r.val + L + j, by omega⟩, ?_, by dsimp; omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold inSecondHalf; dsimp; omega⟩
      · intro t ht; have h := (Finset.mem_filter.mp ht).2; unfold inSecondHalf at h
        congr 1; omega
  rw [hext]; unfold bobNewEntropyDrop; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  by_cases hk : cutIdx strat e tStar xy ≤ k.val ∧ k.val % 2 = 1
  · simp only [hk, and_self, ↓reduceIte]
    -- Telescope `∑ j ∈ Finset.range L, deltaBit s k (c_r + j) xy = H_k(c_r) - H_k(c_r + L)`!
    have htel : ∀ n : ℕ,
        ∑ j ∈ Finset.range n, deltaBit (strat.noiseless e) k (blockStart off L r.val + L + j) xy =
        bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L)
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) -
        bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L + n)
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L + n) xy) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]; unfold deltaBit
        rw [show blockStart off L r.val + L + (n + 1) = blockStart off L r.val + L + n + 1 by omega]; ring
    have h2L_eq : ∀ a b : ℕ, a = b →
        bitCondEntropy (strat.noiseless e) k a ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore (strat.noiseless e) a xy) =
        bitCondEntropy (strat.noiseless e) k b ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore (strat.noiseless e) b xy) :=
      fun _ _ h => by subst h; rfl
    rw [htel L, h2L_eq (blockStart off L r.val + L + L) (blockStart off L r.val + 2 * L) (by ring)]
  · simp [hk]

/-- Alice-side twin of `transcriptBefore_of_bobView`: for fixed erasure mask `e`, Alice's input `x`
and her received messages `heardAlice` before slot `t` uniquely determine `transcriptBefore (strat.noiseless e) t`. -/
theorem transcriptBefore_of_aliceView {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (t : ℕ) (ht : t ≤ N) (xy1 xy2 : TreeInput T 0 × TreeInput T 1)
    (hX : xy1.1 = xy2.1)
    (hA : ∀ u : Fin t,
      heardAlice strat (xy1, e) ⟨u.val, lt_of_lt_of_le u.isLt ht⟩ =
      heardAlice strat (xy2, e) ⟨u.val, lt_of_lt_of_le u.isLt ht⟩) :
    transcriptBefore (strat.noiseless e) t xy1 = transcriptBefore (strat.noiseless e) t xy2 := by
  have hrun : ∀ (m : ℕ) (hm : m ≤ t),
      strat.run xy1.1 xy1.2 e m (le_trans hm ht) = strat.run xy2.1 xy2.2 e m (le_trans hm ht) := by
    intro m; induction m with
    | zero => intro _; funext i; exact Fin.elim0 i
    | succ m ih =>
      intro hm; funext i
      by_cases hlt : i.val < m
      · have h1 := strat.run_castLE xy1.1 xy1.2 e (Nat.le_succ m) (le_trans hm ht) ⟨i.val, hlt⟩
        have h2 := strat.run_castLE xy2.1 xy2.2 e (Nat.le_succ m) (le_trans hm ht) ⟨i.val, hlt⟩
        have hcast : Fin.castLE (Nat.le_succ m) ⟨i.val, hlt⟩ = i := Fin.ext rfl
        rw [hcast] at h1 h2; rw [h1, h2]
        exact congrFun (ih (Nat.le_of_succ_le hm)) ⟨i.val, hlt⟩
      · have hi : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        set v : Fin N := ⟨m, lt_of_lt_of_le hm ht⟩
        rw [hi, strat.run_last xy1.1 xy1.2 e v, strat.run_last xy2.1 xy2.2 e v]
        by_cases hev : e v = true
        · simp [hev]
        · have hevF : e v = false := Bool.eq_false_iff.mpr hev
          simp only [hevF, Bool.false_eq_true, ↓reduceIte]
          by_cases hs : strat.schedule v = true
          · -- Bob's slot: `heardAlice` records Bob's unerased message directly!
            have hAv := hA ⟨m, hm⟩
            unfold heardAlice heard at hAv
            change (if strat.schedule v = false then none else strat.run xy1.1 xy1.2 e N le_rfl v) =
                   (if strat.schedule v = false then none else strat.run xy2.1 xy2.2 e N le_rfl v) at hAv
            simp only [hs, Bool.true_eq_false, ↓reduceIte] at hAv
            have h1 := strat.run_castLE xy1.1 xy1.2 e v.isLt le_rfl (Fin.last v.val)
            have h2 := strat.run_castLE xy2.1 xy2.2 e v.isLt le_rfl (Fin.last v.val)
            have hcast : Fin.castLE v.isLt (Fin.last v.val) = v := Fin.ext rfl
            rw [hcast] at h1 h2
            rw [h1, h2, strat.run_last, strat.run_last] at hAv
            simpa [hevF] using hAv
          · -- Alice's slot: Alice's send depends only on `(xy.1, run m)`!
            have hsF : strat.schedule v = false := Bool.eq_false_iff.mpr hs
            have hprev := ih (Nat.le_of_succ_le hm)
            congr 1; unfold OrderedStrategy.send
            simp only [hsF, Bool.false_eq_true, ↓reduceIte]
            rw [congrArg (heard strat.schedule false v.isLt.le) hprev, hX]
  funext d
  have h1 := strat.run_castLE xy1.1 xy1.2 e (lt_of_lt_of_le d.2 ht) (le_refl _) (Fin.last d.1.1.val)
  have h2 := strat.run_castLE xy2.1 xy2.2 e (lt_of_lt_of_le d.2 ht) (le_refl _) (Fin.last d.1.1.val)
  have hrm := congrFun (hrun (d.1.1.val + 1) d.2) (Fin.last d.1.1.val)
  rw [strat.run_last, strat.run_last] at hrm
  simp only [d.1.2, Bool.false_eq_true, ↓reduceIte] at hrm
  have hsend : strat.send xy1.1 xy1.2 d.1.1 (strat.run xy1.1 xy1.2 e d.1.1.val d.1.1.isLt.le) =
               strat.send xy2.1 xy2.2 d.1.1 (strat.run xy2.1 xy2.2 e d.1.1.val d.1.1.isLt.le) :=
    Option.some.inj hrm
  dsimp only [transcriptBefore]
  rw [← send_eq_noiseless_transcript strat e xy1 d.1.1 d.1.2,
      ← send_eq_noiseless_transcript strat e xy2 d.1.1 d.1.2]
  exact hsend

/-- Chain rule for `H(P | X, m₀, V_{< m₀}, Π_{< t})` when `t ≥ tStar.val`:
equals `E[∑_{k ≥ m₀, k odd} bitCondEntropy s k t (prefix k) (transcriptBefore s t)]`. -/
theorem condEntropy_path_given_x_cut_transcript {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (t : ℕ) (ht : tStar.val ≤ t) :
    let s := strat.noiseless e
    let K : (TreeInput T 0 × TreeInput T 1) →
        TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (DeliveredBefore e t → Bool) :=
      fun xy => (xy.1, ⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩,
        fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
        transcriptBefore s t xy)
    condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, K xy)) =
    distExpect (treeLaw T) (fun xy =>
      ∑ k : Fin T, if cutIdx strat e tStar xy ≤ k.val ∧ k.val % 2 = 1 then
        bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)
      else 0) := by
  intro s K
  -- Use `condEntropy_fin_chain_rule` on `P : Fin T → Bool` given `K`:
  rw [condEntropy_fin_chain_rule ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, K xy)), distExpect_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [probDist_map_map]
  -- Swap `(K xy, prefix_k)` to `(prefix_k, K xy)` using `condEntropy_map_equiv_snd`:
  let G : (TreeInput T 0 × TreeInput T 1) →
      (Fin k.val → Bool) × (TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (DeliveredBefore e t → Bool)) :=
    fun xy => ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, K xy)
  have hpref_eq : ∀ xy : TreeInput T 0 × TreeInput T 1, (fun i : Fin k.val => (treeProtocol T).transcript xy.1 xy.2 ⟨i.val, lt_trans i.isLt k.isLt⟩) =
      (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le := fun xy => by
    funext i; exact (treeProtocol T).prefix_castLE xy.1 xy.2 k.isLt.le le_rfl i
  have hG_map : condEntropy ((treeLaw T).map ((fun zb : (Fin T → Bool) × _ => (zb.1 k, (zb.2, fun j : Fin k.val => zb.1 ⟨j.val, lt_trans j.isLt k.isLt⟩))) ∘
        fun xy : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).transcript xy.1 xy.2, K xy))) =
      condEntropy ((treeLaw T).map fun xy : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).transcript xy.1 xy.2 k, G xy)) := by
    have hsw := condEntropy_map_equiv_snd ((treeLaw T).map fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).transcript xy.1 xy.2 k, (K xy, (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)))
      (Equiv.prodComm _ _)
    rw [probDist_map_map] at hsw
    trans (condEntropy ((treeLaw T).map fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).transcript xy.1 xy.2 k, (K xy, (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le))))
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
    set m0 := cutIdx strat e tStar xy0
    set π := transcriptBefore s t xy0
    have hsupp : ∀ xy, (condDist ((treeLaw T).map fun xy' => (xy', G xy')) g).pmf xy ≠ 0 → G xy = g := by
      intro xy hne; by_contra hng; apply hne
      rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos)]
      have hnum : ((treeLaw T).map fun xy' => (xy', G xy')).pmf (xy, g) = 0 := by
        simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy' _; split_ifs with h
        · exfalso; have h1 : xy' = xy := congrArg Prod.fst h; subst h1; exact hng (congrArg Prod.snd h)
        · rfl
      rw [hnum, zero_div]
    -- On fiber `G xy = g`, `cutIdx xy = m0`, `prefix k xy = v`, `transcriptBefore s t xy = π`, `xy.1 = x0`!
    have hconst : ∀ xy, G xy = g →
        (if cutIdx strat e tStar xy ≤ k.val ∧ k.val % 2 = 1 then
          bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)
        else 0) =
        (if m0 ≤ k.val ∧ k.val % 2 = 1 then bitCondEntropy s k t v π else 0) := by
      intro xy hG; have heq := hG.trans hxy0.symm
      have hv' : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = v := congrArg Prod.fst heq
      have hm' : cutIdx strat e tStar xy = m0 := congrArg (fun q => q.2.2.1.val) heq
      have hπ' : transcriptBefore s t xy = π := congrArg (fun q => q.2.2.2.2) heq
      rw [hv', hm', hπ']
    have hrhs : distExpect (condDist ((treeLaw T).map fun xy' => (xy', G xy')) g)
        (fun xy => if cutIdx strat e tStar xy ≤ k.val ∧ k.val % 2 = 1 then
          bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy) else 0) =
        (if m0 ≤ k.val ∧ k.val % 2 = 1 then bitCondEntropy s k t v π else 0) := by
      trans (distExpect (condDist ((treeLaw T).map fun xy' => (xy', G xy')) g)
        (fun _ => if m0 ≤ k.val ∧ k.val % 2 = 1 then bitCondEntropy s k t v π else 0))
      · unfold distExpect; apply Finset.sum_congr rfl; intro xy _
        by_cases h0 : (condDist ((treeLaw T).map fun xy' => (xy', G xy')) g).pmf xy = 0
        · simp [h0]
        · apply congrArg ((condDist ((treeLaw T).map fun xy' => (xy', G xy')) g).pmf xy * ·)
          exact hconst xy (hsupp xy h0)
      · exact distExpect_const _ _
    refine Eq.trans ?_ hrhs.symm
    dsimp only
    -- Now split on `m0 ≤ k.val ∧ k.val % 2 = 1`:
    by_cases hk : m0 ≤ k.val ∧ k.val % 2 = 1
    · rw [ite_eq_left hk]
      -- Rectangle for `(v, π)` at `(k, t)`:
      obtain ⟨A, B, hrect⟩ := simultaneous_prefix_finset_rect_bw s k.isLt.le v π
      have hxy0_in : x0 ∈ A ∧ xy0.2 ∈ B := (hrect x0 xy0.2).mp (Prod.ext rfl rfl)
      have hA_ne : A.Nonempty := ⟨x0, hxy0_in.1⟩
      have hB_ne : B.Nonempty := ⟨xy0.2, hxy0_in.2⟩
      -- Key: since `m0 ≤ k.val` and `tStar.val ≤ t`, `G xy = g ↔ xy.1 = x0 ∧ xy.2 ∈ B`!
      have hG_iff : ∀ xy, G xy = g ↔ xy.1 = x0 ∧ xy.2 ∈ B := by
        intro xy; constructor
        · intro hG; have heq := hG.trans hxy0.symm
          have hx : xy.1 = x0 := congrArg (fun q => q.2.1) heq
          have hv' : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = v := congrArg Prod.fst heq
          have hπ' : transcriptBefore s t xy = π := congrArg (fun q => q.2.2.2.2) heq
          exact ⟨hx, ((hrect xy.1 xy.2).mp (Prod.ext hv' hπ')).2⟩
        · rintro ⟨hx, hyB⟩
          have hvp := (hrect xy.1 xy.2).mpr ⟨hx ▸ hxy0_in.1, hyB⟩
          have hv' : (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le = v := (Prod.ext_iff.mp hvp).1
          have hπ' : transcriptBefore s t xy = π := (Prod.ext_iff.mp hvp).2
          have hcut_eq : cutIdx strat e tStar xy = m0 := by
            have hpref_m : (treeProtocol T).prefix xy0.1 xy0.2 (min m0 T) (min_le_right _ _) =
                           (treeProtocol T).prefix xy.1 xy.2 (min m0 T) (min_le_right _ _) := by
              funext i
              have hik : i.val < k.val := lt_of_lt_of_le (lt_of_lt_of_le i.isLt (min_le_left _ _)) hk.1
              have h1 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 (min_le_right _ _) le_rfl i
              have h2 := (treeProtocol T).prefix_castLE xy.1 xy.2 (min_le_right _ _) le_rfl i
              have h3 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 k.isLt.le le_rfl ⟨i.val, hik⟩
              have h4 := (treeProtocol T).prefix_castLE xy.1 xy.2 k.isLt.le le_rfl ⟨i.val, hik⟩
              exact h1.symm.trans (h3.trans ((congrFun hv' ⟨i.val, hik⟩).symm.trans (h4.symm.trans h2)))
            exact (cutIdx_eq_of_prefix_and_transcript strat e tStar t ht xy0 xy hpref_m hπ'.symm).symm
          rw [← hxy0]; dsimp only [G, K]
          refine Prod.ext hv' (Prod.ext hx (Prod.ext (Fin.ext hcut_eq) (Prod.ext ?_ hπ')))
          funext i; dsimp only; rw [hcut_eq]
          by_cases hi : i.val < m0
          · rw [dite_eq_left hi, dite_eq_left hi]
            have hik : i.val < k.val := lt_of_lt_of_le hi hk.1
            have h1 := ((treeProtocol T).prefix_castLE xy.1 xy.2 k.isLt.le le_rfl ⟨i.val, hik⟩).symm
            have h2 := ((treeProtocol T).prefix_castLE xy0.1 xy0.2 k.isLt.le le_rfl ⟨i.val, hik⟩).symm
            exact h1.symm.trans ((congrFun hv' ⟨i.val, hik⟩).trans h2)
          · rw [dite_eq_right hi, dite_eq_right hi]
      -- Therefore the conditional distribution of `B_k` given `G = g` is `(uniformOn B hB_ne).map (fun y => y.labels ⟨k, v⟩)`!
      have hcd_eq : condDist ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, G xy)) g =
          (uniformOn B hB_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, v⟩) := by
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
            ((uniformOn B hB_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, v⟩)).pmf b *
            ((B.card : ℝ) / (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ)) := by
          simp only [ProbDist.map, treeLaw, ProbDist.prod, ProbDist.uniform, uniformOn, Finset.sum_mul]
          rw [Fintype.sum_prod_type]
          trans (∑ x' : TreeInput T 0, if x' = x0 then ∑ y' : TreeInput T 1,
              if y' ∈ B ∧ y'.labels ⟨⟨k, hk.2⟩, v⟩ = b then
                1 / (Fintype.card (TreeInput T 0) : ℝ) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0 else 0)
          · apply Finset.sum_congr rfl; intro x' _
            by_cases hx' : x' = x0
            · rw [ite_eq_left hx']; apply Finset.sum_congr rfl; intro y' _
              by_cases hy' : y' ∈ B
              · have hG' : G (x', y') = g := (hG_iff (x', y')).mpr ⟨hx', hy'⟩
                have hv' : (treeProtocol T).prefix x' y' k.val k.isLt.le = v := congrArg Prod.fst (hG'.trans hxy0.symm)
                have hlbl : (treeProtocol T).transcript x' y' k = y'.labels ⟨⟨k, hk.2⟩, v⟩ := by
                  rw [(treeProtocol T).transcript_step x' y' k]
                  have heq : (fun i : Fin k.val => (treeProtocol T).transcript x' y' (Fin.castLE k.isLt.le i)) = v := by
                    funext i; exact ((treeProtocol T).prefix_castLE x' y' k.isLt.le le_rfl i).trans (congrFun hv' i)
                  rw [heq]; simp only [treeProtocol, hk.2, show ¬ k.val % 2 = 0 by omega, ↓reduceIte, ↓reduceDIte]; rfl
                by_cases hb : y'.labels ⟨⟨k, hk.2⟩, v⟩ = b
                · rw [ite_eq_left (Prod.ext (hlbl.trans hb) hG'), ite_eq_left ⟨hy', hb⟩]
                · rw [ite_eq_right (fun h => hb (hlbl.symm.trans (congrArg Prod.fst h))),
                      ite_eq_right (fun h => hb h.2)]
              · rw [ite_eq_right (fun h => hy' ((hG_iff (x', y')).mp (congrArg Prod.snd h)).2),
                    ite_eq_right (fun h => hy' h.1)]
            · rw [ite_eq_right hx']; apply Finset.sum_eq_zero; intro y' _
              rw [ite_eq_right (fun h => hx' ((hG_iff (x', y')).mp (congrArg Prod.snd h)).1)]
          · rw [Finset.sum_eq_single x0]
            · rw [ite_eq_left rfl]; apply Finset.sum_congr rfl; intro y' _
              by_cases hy' : y' ∈ B <;> by_cases hb : y'.labels ⟨⟨k, hk.2⟩, v⟩ = b
              · rw [ite_eq_left ⟨hy', hb⟩, ite_eq_left hb, ite_eq_left hy']; field_simp [hB_pos.ne', hC_pos.ne']
              · rw [ite_eq_right (fun h => hb h.2), ite_eq_right hb, zero_mul]
              · rw [ite_eq_right (fun h => hy' h.1), ite_eq_left hb, ite_eq_right hy', zero_mul]
              · rw [ite_eq_right (fun h => hy' h.1), ite_eq_right hb, zero_mul]
            · intro x' _ hne; exact ite_eq_right hne
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hnum, hden, mul_div_cancel_right₀ _ (div_pos hB_pos hC_pos).ne']
      -- Match `shannonEntropy ((uniformOn B).map ...)` with `bitCondEntropy s k t v π` via `condDist_treeLaw_snd`!
      rw [hcd_eq, shannonEntropy_bool]
      have hcd_snd := condDist_treeLaw_snd s k.val k.isLt.le t v π A B hA_ne hB_ne hrect
        (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, v⟩)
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
        have hlbl : (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.2.labels ⟨⟨k, hk.2⟩, v⟩ := by
          rw [(treeProtocol T).transcript_step xy'.1 xy'.2 k]
          have heq : (fun i : Fin k.val => (treeProtocol T).transcript xy'.1 xy'.2 (Fin.castLE k.isLt.le i)) = v := by
            funext i; exact ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl i).trans (congrFun hv' i)
          rw [heq]; simp only [treeProtocol, hk.2, show ¬ k.val % 2 = 0 by omega, ↓reduceIte, ↓reduceDIte]; rfl
        by_cases hc : xy'.2.labels ⟨⟨k, hk.2⟩, v⟩ = true
        · rw [ite_eq_left (Prod.ext hc hvp), ite_eq_left (Prod.ext (hlbl.trans hc) hvp)]
        · rw [ite_eq_right (fun hh => hc (congrArg Prod.fst hh)),
              ite_eq_right (fun hh => hc (hlbl.symm.trans (congrArg Prod.fst hh)))]
      · rw [ite_eq_right (fun hh => hvp (congrArg Prod.snd hh)),
            ite_eq_right (fun hh => hvp (congrArg Prod.snd hh))]
    · -- Either `k < m0` (so `B_k` is already in `pad`) OR `k % 2 = 0` (Alice's bit, determined by `(x0, v)`)!
      rw [ite_eq_right hk]
      -- In both cases, `(treeProtocol T).transcript xy.1 xy.2 k` is constant on `G xy = g`, so conditional entropy is 0!
      have hdet : ∀ xy, G xy = g →
          (treeProtocol T).transcript xy.1 xy.2 k = (treeProtocol T).transcript xy0.1 xy0.2 k := by
        intro xy hG; have heq := hG.trans hxy0.symm
        by_cases hlt : k.val < m0
        · have hpad := congrFun (congrArg (fun q => q.2.2.2.1) heq) k
          have hm' : cutIdx strat e tStar xy = m0 := congrArg (fun q => q.2.2.1.val) heq
          dsimp only [G, K] at hpad; rw [hm', dite_eq_left hlt, dite_eq_left hlt] at hpad; exact hpad
        · have hev : k.val % 2 = 0 := by omega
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
/-- **World-1 vs. World-0 Bob entropy drop transfer (`main.tex` line 522).**
For any `r ∈ goodBlocksSafe` and `tStar ∈ firstHalfAlice r`,
`I_B^{(0)}(r, tStar) - I_B^{(1)}(r, tStar) ≤ 2 * (binaryEntropy ζ + ζ * (L / 2))`,
where `ζ = P(¬ blockAgreeEvent strat off L r tStar)` is the coupling disagreement probability. -/
theorem world1_vs_world0_bob_drop_transfer {T N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hLeven : Even L) (hL : 2 ≤ L) (hK : off + 2 * L * K ≤ N)
    (r : Fin K) (hr : r ∈ goodBlocksSafe strat.schedule off L K hK)
    (tStar : Fin N) (htStar : tStar ∈ firstHalfAlice strat.schedule off L r.val) :
    let P := jointLaw T N ε hε hε'
    let ζ := distExpect P (fun xye => if blockAgreeEvent hK strat r tStar xye then (0 : ℝ) else 1)
    (∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
      maskExpect ε hε hε' (fun e =>
        distExpect (treeLaw T) (fun xy =>
          bobNewEntropyDrop strat (maskW0 off L r.val e) tStar tBob.val xy))) -
    (∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
      maskExpect ε hε hε' (fun e =>
        distExpect (treeLaw T) (fun xy =>
          bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy))) ≤
    2 * (binaryEntropy ζ + ζ * ((L / 2 : ℕ) : ℝ)) := by
  intro P ζ
  have hgood : isGoodBlock strat.schedule off L K hK r :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
  have hcard_bob : (secondHalfBob strat.schedule off L r.val).card = L / 2 :=
    secondHalfBob_card strat.schedule off L K hLeven hL hK (Finset.mem_filter.mp hr).1
  have hcb : blockStart off L r.val + 2 * L ≤ N := by
    unfold blockStart; have := r.isLt
    calc off + 2 * L * r.val + 2 * L = off + 2 * L * (r.val + 1) := by ring
      _ ≤ off + 2 * L * K := Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
      _ ≤ N := hK
  have hc_le : blockStart off L r.val + L ≤ N := by omega
  have htStar_lt_c : tStar.val < blockStart off L r.val + L := by
    unfold firstHalfAlice at htStar
    have hm := (Finset.mem_filter.mp htStar).2.1; unfold inFirstHalf at hm; exact hm.2
  have htStar_in : inBlock off L r.val tStar := by
    unfold firstHalfAlice at htStar
    have hm := (Finset.mem_filter.mp htStar).2.1; unfold inFirstHalf at hm; unfold inBlock; omega
  -- Equivalence `Fin (L / 2) ≃ secondHalfBob r`:
  let eqvBob : Fin (L / 2) ≃ {t : Fin N // t ∈ secondHalfBob strat.schedule off L r.val} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hcard_bob])).symm
  -- For any mask `e` unerased on `inSecondHalf r`, express the sum over `secondHalfBob r` as `H(Y_sec | W_pre) - H(Y_sec | P, W_pre)`!
  let Y_sec : (Fin N → Bool) → (TreeInput T 0 × TreeInput T 1) → (Fin (L / 2) → Bool) :=
    fun e xy j =>
      strat.send xy.1 xy.2 (eqvBob j).1 (strat.run xy.1 xy.2 e (eqvBob j).1.val (eqvBob j).1.isLt.le)
  let W_pre : (Fin N → Bool) → (TreeInput T 0 × TreeInput T 1) →
      TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (Fin (blockStart off L r.val + L) → Option Bool) :=
    fun e xy =>
      (xy.1, ⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩,
       fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
       fun u => heardAlice strat (xy, e) ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩)
  -- Helper: for any fixed `e` unerased on `inSecondHalf r`,
  -- `∑ tBob ∈ secondHalfBob, E[bobNewEntropyDrop e] = H(Y_sec e | W_pre e) - H(Y_sec e | P_path, W_pre e)`!
  have hfixed_eq : ∀ e : Fin N → Bool, (∀ t : Fin N, inSecondHalf off L r.val t → e t = false) →
      (∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
        distExpect (treeLaw T) (fun xy => bobNewEntropyDrop strat e tStar tBob.val xy)) =
      condEntropy ((treeLaw T).map fun xy => (Y_sec e xy, W_pre e xy)) -
      condEntropy ((treeLaw T).map fun xy => (Y_sec e xy, ((treeProtocol T).transcript xy.1 xy.2, W_pre e xy))) := by
    intro e huner
    rw [sum_secondHalfBob_bobNewEntropyDrop_eq_telesc strat off L K hK r e tStar huner]
    -- Split `E[∑ (H_k(c_r) - H_k(b_r))]` into `H(P | K(c_r)) - H(P | K(b_r))`:
    have hsplit : distExpect (treeLaw T) (fun xy =>
          ∑ k : Fin T, if cutIdx strat e tStar xy ≤ k.val ∧ k.val % 2 = 1 then
            bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) -
            bitCondEntropy (strat.noiseless e) k (blockStart off L r.val + 2 * L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy)
          else 0) =
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2,
          (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
           fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
           transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy))) -
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2,
          (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
           fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
           transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy))) := by
      rw [condEntropy_path_given_x_cut_transcript strat e tStar (blockStart off L r.val + L) (by omega),
          condEntropy_path_given_x_cut_transcript strat e tStar (blockStart off L r.val + 2 * L) (by omega),
          ← distExpect_sub]
      congr 1; funext xy; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _
      split_ifs <;> ring
    rw [hsplit]
    -- Show `H(P | K(c_r)) = H(P | W_pre e)` and `H(P | K(b_r)) = H(P | Y_sec e, W_pre e)` by bijective/functional equivalence!
    have hK_c : condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2,
          (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
           fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
           transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy))) =
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, W_pre e xy)) := by
      apply le_antisymm
      · -- `K(c_r)` determines `W_pre e` (so `H(P | K(c_r)) ≤ H(P | W_pre e)`):
        let f_to_W : (TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (DeliveredBefore e (blockStart off L r.val + L) → Bool)) →
            (TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (Fin (blockStart off L r.val + L) → Option Bool)) :=
          fun k => (k.1, k.2.1, k.2.2.1, fun u =>
            let v : Fin N := ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩
            if strat.schedule v = true then
              if hev : e v = false then some (k.2.2.2 ⟨⟨v, hev⟩, u.isLt⟩) else none
            else none)
        have hcomp : ∀ xy, f_to_W (xy.1, ⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩,
            fun i => if hi : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
            transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) = W_pre e xy := by
          intro xy; dsimp only [f_to_W, W_pre]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun u => ?_)))
          set v : Fin N := ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩
          unfold heardAlice heard
          change (if strat.schedule v = true then
              if hev : e v = false then some (transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy ⟨⟨v, hev⟩, u.isLt⟩) else none
            else none) =
            if strat.schedule v = false then none else strat.run xy.1 xy.2 e N le_rfl v
          by_cases hs : strat.schedule v = true
          · simp only [hs, Bool.true_eq_false, ↓reduceIte]
            have h1 := strat.run_castLE xy.1 xy.2 e v.isLt le_rfl (Fin.last v.val)
            have hcast : Fin.castLE v.isLt (Fin.last v.val) = v := Fin.ext rfl
            rw [hcast] at h1; rw [h1, strat.run_last]
            by_cases hev : e v = false
            · rw [dite_eq_left hev, hev]; simp only [Bool.false_eq_true, ↓reduceIte]
              dsimp only [transcriptBefore]; rw [send_eq_noiseless_transcript strat e xy v hev]
            · have hevT : e v = true := Bool.eq_true_of_not_eq_false hev
              rw [dite_eq_right hev, hevT]; simp
          · have hsF : strat.schedule v = false := Bool.eq_false_iff.mpr hs
            simp only [hsF, Bool.false_eq_true, ↓reduceIte]
        have hle := condEntropy_map_snd_le ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2,
          (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
           fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
           transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy))) f_to_W
        rw [probDist_map_map] at hle
        have hmeq : ((treeLaw T).map ((fun p => (p.1, f_to_W p.2)) ∘ fun xy => ((treeProtocol T).transcript xy.1 xy.2,
            (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
             fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
             transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy)))) =
            ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, W_pre e xy)) := by
          congr 1; funext xy; exact Prod.ext rfl (hcomp xy)
        rwa [hmeq] at hle
      · -- Conversely `W_pre e` determines `K(c_r)` (so `H(P | W_pre e) ≤ H(P | K(c_r))`):
        let f_to_K : (TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (Fin (blockStart off L r.val + L) → Option Bool)) →
            (TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (DeliveredBefore e (blockStart off L r.val + L) → Bool)) :=
          fun w => if h : ∃ xy, W_pre e xy = w then
            let xy := h.choose
            (xy.1, ⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩,
             fun i => if hi : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
             transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy)
          else (w.1, w.2.1, w.2.2.1, fun _ => false)
        have hcomp : ∀ xy, f_to_K (W_pre e xy) =
            (xy.1, ⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩,
             fun i => if hi : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
             transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy) := by
          intro xy; dsimp only [f_to_K]; rw [dite_eq_left ⟨xy, rfl⟩]
          set xy' := (⟨xy, rfl⟩ : ∃ xy', W_pre e xy' = W_pre e xy).choose
          have hW : W_pre e xy' = W_pre e xy := (⟨xy, rfl⟩ : ∃ xy', W_pre e xy' = W_pre e xy).choose_spec
          dsimp only [W_pre] at hW
          have hx : xy'.1 = xy.1 := congrArg (fun q => q.1) hW
          have hm : cutIdx strat e tStar xy' = cutIdx strat e tStar xy := congrArg (fun q => q.2.1.val) hW
          have hpad : (fun i : Fin T => if hi : i.val < cutIdx strat e tStar xy' then (treeProtocol T).transcript xy'.1 xy'.2 i else false) =
                      (fun i : Fin T => if hi : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false) :=
            congrArg (fun q => q.2.2.1) hW
          have hA : ∀ u : Fin (blockStart off L r.val + L),
              heardAlice strat (xy', e) ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩ =
              heardAlice strat (xy, e) ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩ :=
            fun u => congrFun (congrArg (fun q => q.2.2.2) hW) u
          exact Prod.ext hx (Prod.ext (Fin.ext hm) (Prod.ext hpad
            (transcriptBefore_of_aliceView strat e (blockStart off L r.val + L) hc_le xy' xy hx hA)))
        have hle := condEntropy_map_snd_le ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, W_pre e xy)) f_to_K
        rw [probDist_map_map] at hle
        have hmeq : ((treeLaw T).map ((fun p => (p.1, f_to_K p.2)) ∘ fun xy => ((treeProtocol T).transcript xy.1 xy.2, W_pre e xy))) =
            ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2,
              (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
               fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
               transcriptBefore (strat.noiseless e) (blockStart off L r.val + L) xy))) := by
          congr 1; funext xy; exact Prod.ext rfl (hcomp xy)
        rwa [hmeq] at hle
    have hK_b : condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2,
          (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
           fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
           transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy))) =
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (Y_sec e xy, W_pre e xy))) := by
      apply le_antisymm
      · -- `K(b_r)` determines `(Y_sec e, W_pre e)` (so `H(P | K(b_r)) ≤ H(P | Y_sec e, W_pre e)`):
        let f_to_YW : (TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (DeliveredBefore e (blockStart off L r.val + 2 * L) → Bool)) →
            ((Fin (L / 2) → Bool) × (TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (Fin (blockStart off L r.val + L) → Option Bool))) :=
          fun k =>
            (fun j =>
              have hv_sec : inSecondHalf off L r.val (eqvBob j).1 := (Finset.mem_filter.mp (eqvBob j).2).2.1
              k.2.2.2 ⟨⟨(eqvBob j).1, huner (eqvBob j).1 hv_sec⟩, hv_sec.2⟩,
             (k.1, k.2.1, k.2.2.1, fun u =>
              let v : Fin N := ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩
              if strat.schedule v = true then
                if hev : e v = false then some (k.2.2.2 ⟨⟨v, hev⟩, by dsimp only [v]; have := u.isLt; omega⟩) else none
              else none))
        have hcomp : ∀ xy, f_to_YW (xy.1, ⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩,
            fun i => if hi : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
            transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy) = (Y_sec e xy, W_pre e xy) := by
          intro xy; apply Prod.ext
          · funext j; dsimp only [f_to_YW, Y_sec, transcriptBefore]
            have hv_sec : inSecondHalf off L r.val (eqvBob j).1 := (Finset.mem_filter.mp (eqvBob j).2).2.1
            exact (send_eq_noiseless_transcript strat e xy (eqvBob j).1 (huner (eqvBob j).1 hv_sec)).symm
          · dsimp only [f_to_YW, W_pre]
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun u => ?_)))
            set v : Fin N := ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩
            unfold heardAlice heard
            change (if strat.schedule v = true then
                if hev : e v = false then some (transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy ⟨⟨v, hev⟩, by dsimp only [v]; have := u.isLt; omega⟩) else none
              else none) =
              if strat.schedule v = false then none else strat.run xy.1 xy.2 e N le_rfl v
            by_cases hs : strat.schedule v = true
            · simp only [hs, Bool.true_eq_false, ↓reduceIte]
              have h1 := strat.run_castLE xy.1 xy.2 e v.isLt le_rfl (Fin.last v.val)
              have hcast : Fin.castLE v.isLt (Fin.last v.val) = v := Fin.ext rfl
              rw [hcast] at h1; rw [h1, strat.run_last]
              by_cases hev : e v = false
              · rw [dite_eq_left hev, hev]; simp only [Bool.false_eq_true, ↓reduceIte]
                dsimp only [transcriptBefore]; rw [send_eq_noiseless_transcript strat e xy v hev]
              · have hevT : e v = true := Bool.eq_true_of_not_eq_false hev
                rw [dite_eq_right hev, hevT]; simp
            · have hsF : strat.schedule v = false := Bool.eq_false_iff.mpr hs
              simp only [hsF, Bool.false_eq_true, ↓reduceIte]
        have hle := condEntropy_map_snd_le ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2,
          (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
           fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
           transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy))) f_to_YW
        rw [probDist_map_map] at hle
        have hmeq : ((treeLaw T).map ((fun p => (p.1, f_to_YW p.2)) ∘ fun xy => ((treeProtocol T).transcript xy.1 xy.2,
            (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
             fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
             transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy)))) =
            ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (Y_sec e xy, W_pre e xy))) := by
          congr 1; funext xy; exact Prod.ext rfl (hcomp xy)
        rwa [hmeq] at hle
      · -- Conversely `(Y_sec e, W_pre e)` determines `K(b_r)` (so `H(P | Y_sec e, W_pre e) ≤ H(P | K(b_r))`):
        let f_to_K : ((Fin (L / 2) → Bool) × (TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (Fin (blockStart off L r.val + L) → Option Bool))) →
            (TreeInput T 0 × Fin (T + 2) × (Fin T → Bool) × (DeliveredBefore e (blockStart off L r.val + 2 * L) → Bool)) :=
          fun yw => if h : ∃ xy, (Y_sec e xy, W_pre e xy) = yw then
            let xy := h.choose
            (xy.1, ⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩,
             fun i => if hi : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
             transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy)
          else (yw.2.1, yw.2.2.1, yw.2.2.2.1, fun _ => false)
        have hcomp : ∀ xy, f_to_K (Y_sec e xy, W_pre e xy) =
            (xy.1, ⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩,
             fun i => if hi : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
             transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy) := by
          intro xy; dsimp only [f_to_K]; rw [dite_eq_left ⟨xy, rfl⟩]
          set xy' := (⟨xy, rfl⟩ : ∃ xy', (Y_sec e xy', W_pre e xy') = (Y_sec e xy, W_pre e xy)).choose
          have hYW : (Y_sec e xy', W_pre e xy') = (Y_sec e xy, W_pre e xy) :=
            (⟨xy, rfl⟩ : ∃ xy', (Y_sec e xy', W_pre e xy') = (Y_sec e xy, W_pre e xy)).choose_spec
          have hY := congrArg Prod.fst hYW
          have hW := congrArg Prod.snd hYW
          dsimp only [W_pre] at hW
          have hx : xy'.1 = xy.1 := congrArg (fun q => q.1) hW
          have hm : cutIdx strat e tStar xy' = cutIdx strat e tStar xy := congrArg (fun q => q.2.1.val) hW
          have hpad : (fun i : Fin T => if hi : i.val < cutIdx strat e tStar xy' then (treeProtocol T).transcript xy'.1 xy'.2 i else false) =
                      (fun i : Fin T => if hi : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false) :=
            congrArg (fun q => q.2.2.1) hW
          have hA : ∀ u : Fin (blockStart off L r.val + 2 * L),
              heardAlice strat (xy', e) ⟨u.val, lt_of_lt_of_le u.isLt hcb⟩ =
              heardAlice strat (xy, e) ⟨u.val, lt_of_lt_of_le u.isLt hcb⟩ := by
            intro u
            by_cases hlt : u.val < blockStart off L r.val + L
            · exact congrFun (congrArg (fun q => q.2.2.2) hW) ⟨u.val, hlt⟩
            · set v : Fin N := ⟨u.val, lt_of_lt_of_le u.isLt hcb⟩
              have hv_sec : inSecondHalf off L r.val v := by unfold inSecondHalf; dsimp only [v]; omega
              unfold heardAlice heard
              by_cases hs : strat.schedule v = true
              · simp only [Fin.castLE_refl, hs, Bool.true_eq_false, ↓reduceIte]
                have hv_mem : v ∈ secondHalfBob strat.schedule off L r.val :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_sec, hs⟩
                have hevF : e v = false := huner v hv_sec
                have h1 := strat.run_castLE xy'.1 xy'.2 e v.isLt le_rfl (Fin.last v.val)
                have h2 := strat.run_castLE xy.1 xy.2 e v.isLt le_rfl (Fin.last v.val)
                have hcast : Fin.castLE v.isLt (Fin.last v.val) = v := Fin.ext rfl
                rw [hcast] at h1 h2; rw [h1, h2, strat.run_last, strat.run_last]
                simp only [hevF, Bool.false_eq_true, ↓reduceIte]
                have hYj := congrFun hY (eqvBob.symm ⟨v, hv_mem⟩)
                dsimp only [Y_sec] at hYj; rw [Equiv.apply_symm_apply] at hYj; exact congrArg some hYj
              · have hsF : strat.schedule v = false := Bool.eq_false_iff.mpr hs
                simp only [Fin.castLE_refl, hsF, Bool.false_eq_true, ↓reduceIte]
          exact Prod.ext hx (Prod.ext (Fin.ext hm) (Prod.ext hpad
            (transcriptBefore_of_aliceView strat e (blockStart off L r.val + 2 * L) hcb xy' xy hx hA)))
        have hle := condEntropy_map_snd_le ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (Y_sec e xy, W_pre e xy))) f_to_K
        rw [probDist_map_map] at hle
        have hmeq : ((treeLaw T).map ((fun p => (p.1, f_to_K p.2)) ∘ fun xy => ((treeProtocol T).transcript xy.1 xy.2, (Y_sec e xy, W_pre e xy)))) =
            ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2,
              (xy.1, (⟨cutIdx strat e tStar xy, cutIdx_lt_add_two strat e tStar xy⟩ : Fin (T + 2)),
               fun i => if h : i.val < cutIdx strat e tStar xy then (treeProtocol T).transcript xy.1 xy.2 i else false,
               transcriptBefore (strat.noiseless e) (blockStart off L r.val + 2 * L) xy))) := by
          congr 1; funext xy; exact Prod.ext rfl (hcomp xy)
        rwa [hmeq] at hle
    rw [hK_c, hK_b]
    -- Chain rule: `H(P | W_pre) - H(P | Y_sec, W_pre) = H(Y_sec | W_pre) - H(Y_sec | P, W_pre)`!
    have hch1 := condEntropy_pair ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (Y_sec e xy, W_pre e xy)))
    have hch2 := condEntropy_pair ((treeLaw T).map fun xy => (Y_sec e xy, ((treeProtocol T).transcript xy.1 xy.2, W_pre e xy)))
    have hsw := condEntropy_map_equiv_fst ((treeLaw T).map fun xy => (((treeProtocol T).transcript xy.1 xy.2, Y_sec e xy), W_pre e xy))
      (Equiv.prodComm _ _)
    simp_rw [probDist_map_map] at hch1 hch2 hsw
    dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hch1 hch2 hsw
    linarith
  -- Apply `hfixed_eq` to World 0 (`maskW0`) and World 1 (`maskW1`), and lift to `jointLaw` via `condEntropy_jointLaw_eq_maskExpect`!
  have huner0 : ∀ (e : Fin N → Bool) (t : Fin N), inSecondHalf off L r.val t → maskW0 off L r.val e t = false := fun e t ht => by
    unfold maskW0; exact ite_eq_left (by unfold inSecondHalf at ht; unfold inBlock; omega)
  have huner1 : ∀ (e : Fin N → Bool) (t : Fin N), inSecondHalf off L r.val t → maskW1 off L r.val e tStar t = false := fun e t ht => by
    unfold maskW1
    have hne : t ≠ tStar := fun h => by subst h; unfold inSecondHalf at ht; omega
    rw [ite_eq_right hne]
    exact ite_eq_left (by unfold inSecondHalf at ht; unfold inBlock; omega)
  rw [← maskExpect_sum, ← maskExpect_sum]
  have hW0_eq : maskExpect ε hε hε' (fun e => ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
        distExpect (treeLaw T) (fun xy => bobNewEntropyDrop strat (maskW0 off L r.val e) tStar tBob.val xy)) =
      condEntropy (P.map fun xye => (Y_sec (maskW0 off L r.val xye.2) xye.1,
        (W_pre (maskW0 off L r.val xye.2) xye.1, xye.2))) -
      condEntropy (P.map fun xye => (Y_sec (maskW0 off L r.val xye.2) xye.1,
        (((treeProtocol T).transcript xye.1.1 xye.1.2, W_pre (maskW0 off L r.val xye.2) xye.1), xye.2))) := by
    dsimp only [P]
    rw [condEntropy_jointLaw_eq_maskExpect hε hε'
          (fun xy e => Y_sec (maskW0 off L r.val e) xy)
          (fun xy e => W_pre (maskW0 off L r.val e) xy),
        condEntropy_jointLaw_eq_maskExpect hε hε'
          (fun xy e => Y_sec (maskW0 off L r.val e) xy)
          (fun xy e => ((treeProtocol T).transcript xy.1 xy.2, W_pre (maskW0 off L r.val e) xy)),
        ← maskExpect_sub]
    congr 1; funext e; exact hfixed_eq (maskW0 off L r.val e) (huner0 e)
  have hW1_eq : maskExpect ε hε hε' (fun e => ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
        distExpect (treeLaw T) (fun xy => bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy)) =
      condEntropy (P.map fun xye => (Y_sec (maskW1 off L r.val xye.2 tStar) xye.1,
        (W_pre (maskW1 off L r.val xye.2 tStar) xye.1, xye.2))) -
      condEntropy (P.map fun xye => (Y_sec (maskW1 off L r.val xye.2 tStar) xye.1,
        (((treeProtocol T).transcript xye.1.1 xye.1.2, W_pre (maskW1 off L r.val xye.2 tStar) xye.1), xye.2))) := by
    dsimp only [P]
    rw [condEntropy_jointLaw_eq_maskExpect hε hε'
          (fun xy e => Y_sec (maskW1 off L r.val e tStar) xy)
          (fun xy e => W_pre (maskW1 off L r.val e tStar) xy),
        condEntropy_jointLaw_eq_maskExpect hε hε'
          (fun xy e => Y_sec (maskW1 off L r.val e tStar) xy)
          (fun xy e => ((treeProtocol T).transcript xy.1 xy.2, W_pre (maskW1 off L r.val e tStar) xy)),
        ← maskExpect_sub]
    congr 1; funext e; exact hfixed_eq (maskW1 off L r.val e tStar) (huner1 e)
  rw [hW0_eq, hW1_eq]
  -- On `blockAgreeEvent`, BOTH `Y_sec` and `W_pre` agree between `maskW0` and `maskW1`!
  have hagree_Y : ∀ xye, blockAgreeEvent hK strat r tStar xye →
      Y_sec (maskW1 off L r.val xye.2 tStar) xye.1 = Y_sec (maskW0 off L r.val xye.2) xye.1 := by
    intro xye hD; funext j
    have hv_sec : inSecondHalf off L r.val (eqvBob j).1 := (Finset.mem_filter.mp (eqvBob j).2).2.1
    have hv_bob : strat.schedule (eqvBob j).1 = true := (Finset.mem_filter.mp (eqvBob j).2).2.2
    have hha : heardAlice strat (xye.1, maskW1 off L r.val xye.2 tStar) (eqvBob j).1 =
               heardAlice strat (xye.1, maskW0 off L r.val xye.2) (eqvBob j).1 := by
      have hj_lt : (eqvBob j).1.val - blockStart off L r.val < 2 * L := by unfold inSecondHalf at hv_sec; omega
      have hbl := congrFun hD ⟨(eqvBob j).1.val - blockStart off L r.val, hj_lt⟩
      dsimp only [heardAliceBlock] at hbl
      have hidx : (⟨blockStart off L r.val + ((eqvBob j).1.val - blockStart off L r.val), by
            unfold inSecondHalf at hv_sec; omega⟩ : Fin N) = (eqvBob j).1 :=
        Fin.ext (by unfold inSecondHalf at hv_sec; dsimp; omega)
      rw [hidx] at hbl; exact hbl
    unfold heardAlice heard at hha
    have h1 := strat.run_castLE xye.1.1 xye.1.2 (maskW1 off L r.val xye.2 tStar) (eqvBob j).1.isLt le_rfl (Fin.last (eqvBob j).1.val)
    have h2 := strat.run_castLE xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) (eqvBob j).1.isLt le_rfl (Fin.last (eqvBob j).1.val)
    have hcast : Fin.castLE (eqvBob j).1.isLt (Fin.last (eqvBob j).1.val) = (eqvBob j).1 := Fin.ext rfl
    rw [hcast] at h1 h2
    simp only [Fin.castLE_refl, hv_bob, Bool.true_eq_false, ↓reduceIte, h1, h2, strat.run_last,
      huner1 xye.2 (eqvBob j).1 hv_sec, huner0 xye.2 (eqvBob j).1 hv_sec, Bool.false_eq_true] at hha
    exact Option.some.inj hha
  have hagree_W : ∀ xye, blockAgreeEvent hK strat r tStar xye →
      W_pre (maskW1 off L r.val xye.2 tStar) xye.1 = W_pre (maskW0 off L r.val xye.2) xye.1 := by
    intro xye hD
    have hcut : cutIdx strat (maskW1 off L r.val xye.2 tStar) tStar xye.1 =
                cutIdx strat (maskW0 off L r.val xye.2) tStar xye.1 :=
      cutIdx_world01_eq strat off L r.val xye.2 tStar xye.1
    have hpad_eq :
        (fun i : Fin T => if h : i.val < cutIdx strat (maskW1 off L r.val xye.2 tStar) tStar xye.1 then (treeProtocol T).transcript xye.1.1 xye.1.2 i else false) =
        (fun i : Fin T => if h : i.val < cutIdx strat (maskW0 off L r.val xye.2) tStar xye.1 then (treeProtocol T).transcript xye.1.1 xye.1.2 i else false) := by
      have hm : ∀ a b : ℕ, a = b →
          (fun i : Fin T => if h : i.val < a then (treeProtocol T).transcript xye.1.1 xye.1.2 i else false) =
          (fun i : Fin T => if h : i.val < b then (treeProtocol T).transcript xye.1.1 xye.1.2 i else false) :=
        fun _ _ h => by subst h; rfl
      exact hm _ _ hcut
    have hha_eq :
        (fun u : Fin (blockStart off L r.val + L) => heardAlice strat (xye.1, maskW1 off L r.val xye.2 tStar) ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩) =
        (fun u : Fin (blockStart off L r.val + L) => heardAlice strat (xye.1, maskW0 off L r.val xye.2) ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩) := by
      funext u
      set v : Fin N := ⟨u.val, lt_of_lt_of_le u.isLt hc_le⟩
      by_cases hlt : u.val < blockStart off L r.val
      · have hmask : ∀ s : Fin N, s.val < blockStart off L r.val →
            maskW1 off L r.val xye.2 tStar s = maskW0 off L r.val xye.2 s := by
          intro s hs; unfold maskW1 maskW0
          have hnot : ¬ inBlock off L r.val s := by unfold inBlock; omega
          have hne : s ≠ tStar := fun h => by subst h; exact hnot htStar_in
          rw [ite_eq_right hne, ite_eq_right hnot]
        have hrun_eq := run_eq_of_mask_eq_lt strat xye.1.1 xye.1.2
          (maskW1 off L r.val xye.2 tStar) (maskW0 off L r.val xye.2)
          (blockStart off L r.val) (by omega) hmask
        have hv_lt : v.val + 1 ≤ blockStart off L r.val := by dsimp only [v]; omega
        have h4 := strat.run_castLE xye.1.1 xye.1.2 (maskW1 off L r.val xye.2 tStar) hv_lt (by omega) (Fin.last v.val)
        have h5 := strat.run_castLE xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) hv_lt (by omega) (Fin.last v.val)
        have h6 : strat.run xye.1.1 xye.1.2 (maskW1 off L r.val xye.2 tStar) (v.val + 1) v.isLt (Fin.last v.val) =
                  strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) (v.val + 1) v.isLt (Fin.last v.val) := by
          rw [← h4, ← h5]; exact congrFun hrun_eq (Fin.castLE hv_lt (Fin.last v.val))
        have h7 := strat.run_castLE xye.1.1 xye.1.2 (maskW1 off L r.val xye.2 tStar) v.isLt le_rfl (Fin.last v.val)
        have h8 := strat.run_castLE xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) v.isLt le_rfl (Fin.last v.val)
        have hcast2 : Fin.castLE v.isLt (Fin.last v.val) = v := Fin.ext rfl
        rw [hcast2] at h7 h8
        unfold heardAlice heard; simp only [Fin.castLE_refl]
        change (if strat.schedule v = false then none else strat.run xye.1.1 xye.1.2 (maskW1 off L r.val xye.2 tStar) N le_rfl v) =
               (if strat.schedule v = false then none else strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) N le_rfl v)
        rw [h7, h8, h6]
      · have hj_lt : u.val - blockStart off L r.val < 2 * L := by have := u.isLt; omega
        have hbl := congrFun hD ⟨u.val - blockStart off L r.val, hj_lt⟩
        dsimp only [heardAliceBlock] at hbl
        have hidx : (⟨blockStart off L r.val + (u.val - blockStart off L r.val), by omega⟩ : Fin N) = v :=
          Fin.ext (by dsimp only [v]; omega)
        rw [hidx] at hbl; exact hbl
    exact Prod.ext rfl (Prod.ext (Fin.ext hcut) (Prod.ext hpad_eq hha_eq))
  -- Apply `condEntropy_transfer_bits_both` twice!
  have ht1 := condEntropy_transfer_bits_both P
    (fun xye => Y_sec (maskW0 off L r.val xye.2) xye.1)
    (fun xye => Y_sec (maskW1 off L r.val xye.2 tStar) xye.1)
    (fun xye => (W_pre (maskW0 off L r.val xye.2) xye.1, xye.2))
    (fun xye => (W_pre (maskW1 off L r.val xye.2 tStar) xye.1, xye.2))
    (blockAgreeEvent hK strat r tStar)
    hagree_Y (fun xye hD => Prod.ext (hagree_W xye hD) rfl)
  have ht2 := condEntropy_transfer_bits_both P
    (fun xye => Y_sec (maskW1 off L r.val xye.2 tStar) xye.1)
    (fun xye => Y_sec (maskW0 off L r.val xye.2) xye.1)
    (fun xye => (((treeProtocol T).transcript xye.1.1 xye.1.2, W_pre (maskW1 off L r.val xye.2 tStar) xye.1), xye.2))
    (fun xye => (((treeProtocol T).transcript xye.1.1 xye.1.2, W_pre (maskW0 off L r.val xye.2) xye.1), xye.2))
    (blockAgreeEvent hK strat r tStar)
    (fun xye hD => (hagree_Y xye hD).symm)
    (fun xye hD => Prod.ext (Prod.ext rfl (hagree_W xye hD).symm) rfl)
  dsimp only at ht1 ht2
  linarith

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
