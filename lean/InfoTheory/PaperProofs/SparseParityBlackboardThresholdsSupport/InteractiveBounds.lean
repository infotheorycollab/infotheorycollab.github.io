import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.AdaptiveTrace
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.SimultaneousBounds

/-! Remaining clauses of Theorem 2 (Adaptive Interactive Blackboard Lower Bound):
- Reverse-KL binary monotonicity and uniform decoding reduction
- Full transcript-average reverse-KL upper bound for adaptive blackboard trees
- Public-coin adaptive interactive lower bound
- Asymptotics of `reversePenalty` and `d_KL(1/N ‖ 2/3)`, and numerical floor at `N = 2`. -/

open Finset Real InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-! ### Part 1: Reverse-KL decoding reduction -/

private theorem divergence_eq_bits' {α : Type*} [Fintype α] (P Q : ProbDist α) :
    finiteDivergence P.pmf Q.pmf = log 2 * klDivergence P Q := by
  unfold finiteDivergence klDivergence
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : P.pmf x = 0
  · simp [h]
  · rw [if_neg (not_le.mpr (lt_of_le_of_ne (P.nonneg x) (Ne.symm h)))]
    unfold log2
    field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    <;> ring

private theorem divergence_dataProcessing' {α β : Type*} [Fintype α] [Fintype β]
    (P Q : ProbDist α) (h : AbsCont P Q) (f : α → β) :
    finiteDivergence (P.map f).pmf (Q.map f).pmf ≤ finiteDivergence P.pmf Q.pmf := by
  rw [divergence_eq_bits', divergence_eq_bits']
  exact mul_le_mul_of_nonneg_left (Bridge.klDivergence_map_le f P Q h) (log_nonneg (by norm_num))

/-- `p ↦ d_KL(q ‖ p)` is nondecreasing on `[2/3, 1)` whenever `q ∈ (0, 1/2]`. -/
theorem binaryDivergence_reverse_monotone {q p : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ico (2 / 3 : ℝ) 1) :
    binaryDivergence q (2 / 3) ≤ binaryDivergence q p := by
  have hderiv : ∀ x ∈ Set.Ioo (2 / 3 : ℝ) 1,
      HasDerivAt (fun t => binaryDivergence q t) ((x - q) / (x * (1 - x))) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hq0 : 0 < q := hq.1
    have h1q0 : 0 < 1 - q := by linarith [hq.2]
    have h1 : HasDerivAt (fun t => q * log (q / t)) (-(q / x)) x := by
      have hdiv : HasDerivAt (fun t => q / t) (-(q / x ^ 2)) x := by
        have h := (hasDerivAt_inv hx0.ne').const_mul q
        have heq : (fun t : ℝ => q / t) = (fun t => q * t⁻¹) := funext fun t => div_eq_mul_inv q t
        rw [heq]
        exact h.congr_deriv (by ring)
      have hlog := hdiv.log (div_pos hq0 hx0).ne'
      have hmul := hlog.const_mul q
      exact hmul.congr_deriv (by field_simp [hx0.ne', hq0.ne'])
    have h2 : HasDerivAt (fun t => (1 - q) * log ((1 - q) / (1 - t))) ((1 - q) / (1 - x)) x := by
      have hsub : HasDerivAt (fun t => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hinv : HasDerivAt (fun t => (1 - t)⁻¹) (1 / (1 - x) ^ 2) x :=
        (hsub.inv hx1.ne').congr_deriv (by ring)
      have hdiv : HasDerivAt (fun t => (1 - q) / (1 - t)) ((1 - q) / (1 - x) ^ 2) x := by
        have h := hinv.const_mul (1 - q)
        have heq : (fun t : ℝ => (1 - q) / (1 - t)) = (fun t => (1 - q) * (1 - t)⁻¹) :=
          funext fun t => div_eq_mul_inv (1 - q) (1 - t)
        rw [heq]
        exact h.congr_deriv (by ring)
      have hlog := hdiv.log (div_pos h1q0 hx1).ne'
      have hmul := hlog.const_mul (1 - q)
      exact hmul.congr_deriv (by field_simp [hx1.ne', h1q0.ne'])
    exact (h1.add h2).congr_deriv (by field_simp [hx0.ne', hx1.ne']; ring)
  have hcont : ContinuousOn (fun t => binaryDivergence q t) (Set.Icc (2 / 3) p) := by
    unfold binaryDivergence
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact continuousOn_const.div continuousOn_id (fun x hx => (by linarith [hx.1] : (0 : ℝ) < x).ne')
      · intro x hx; exact (div_pos hq.1 (by linarith [hx.1])).ne'
    · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          (fun x hx => (by linarith [hx.2, hp.2] : (0 : ℝ) < 1 - x).ne')
      · intro x hx; exact (div_pos (by linarith [hq.2]) (by linarith [hx.2, hp.2])).ne'
  have hmono : MonotoneOn (fun t => binaryDivergence q t) (Set.Icc (2 / 3) p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    · intro x hx; rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1, hx.2.trans hp.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hx' : x ∈ Set.Ioo (2 / 3 : ℝ) 1 := ⟨hx.1, hx.2.trans hp.2⟩
      rw [(hderiv x hx').deriv]
      exact div_nonneg (by linarith [hx'.1, hq.2]) (mul_nonneg (by linarith [hx'.1]) (by linarith [hx'.2]))
  exact hmono ⟨le_rfl, hp.1⟩ ⟨hp.1, le_rfl⟩ hp.1

/-- Reverse-KL decoding reduction: if `decode` recovers every `s : κ` with probability `≥ 2/3`
under `P s` and `Q ≪ P s` for all `s`, then
`|κ| * d_KL(1/|κ| ‖ 2/3) ≤ ∑ s, D(Q ‖ P s)`. -/
theorem uniform_decoding_reverse_lower {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq κ]
    (hcard : 2 ≤ Fintype.card κ) (P : κ → ProbDist α) (Q : ProbDist α)
    (hac : ∀ s, AbsCont Q (P s)) (decode : α → κ)
    (hsucc : ∀ s, (∑ y : α, if decode y = s then (P s).pmf y else 0) ≥ (2 / 3 : ℝ)) :
    (Fintype.card κ : ℝ) * binaryDivergence (1 / Fintype.card κ) (2 / 3) ≤
      ∑ s, finiteDivergence Q.pmf (P s).pmf := by
  classical
  let N : ℝ := Fintype.card κ
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast hcard
  have hNp : 0 < N := by linarith
  let v : ℝ := 1 / N
  have hv : 0 < v := div_pos one_pos hNp
  have hvN : N * v = 1 := by dsimp [v]; field_simp
  let joint (laws : κ → ProbDist α) : ProbDist (κ × α) :=
    ⟨fun z => v * (laws z.1).pmf z.2, fun z => mul_nonneg hv.le ((laws z.1).nonneg z.2), by
      rw [Fintype.sum_prod_type]
      simpa [← mul_sum, ProbDist.sum_one] using hvN⟩
  let JP := joint P
  let JQ := joint (fun _ => Q)
  let hit : κ × α → Bool := fun z => decide (decode z.2 = z.1)
  let p : ℝ := (JP.map hit).pmf true
  have hq : (JQ.map hit).pmf true = v := by
    simp only [ProbDist.map, JQ, joint]
    rw [Fintype.sum_prod_type_right]
    simp only [hit, decide_eq_true_eq, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [← mul_sum, Q.sum_one, mul_one]
  have hp : (2 / 3 : ℝ) ≤ p := by
    simp only [p, ProbDist.map, JP, joint]
    rw [Fintype.sum_prod_type]
    simp only [hit, decide_eq_true_eq]
    have hterm (s : κ) : v * (2 / 3) ≤ ∑ y : α, if decode y = s then v * (P s).pmf y else 0 := by
      calc
        _ ≤ v * (∑ y : α, if decode y = s then (P s).pmf y else 0) :=
          mul_le_mul_of_nonneg_left (hsucc s) hv.le
        _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro y _; split <;> simp_all
    have h := sum_le_sum (fun s (_ : s ∈ univ) => hterm s)
    simp only [sum_const, card_univ, nsmul_eq_mul] at h
    rw [← mul_assoc, hvN, one_mul] at h
    exact h
  have hAbs : AbsCont JQ JP := by
    intro z hz
    change v * (P z.1).pmf z.2 = 0 at hz
    exact mul_eq_zero.mpr (Or.inr (hac z.1 z.2 ((mul_eq_zero.mp hz).resolve_left hv.ne')))
  have hv₂ : v ≤ 1 / 2 := (div_le_iff₀ hNp).2 (by linarith)
  have hp_lt : p < 1 := by
    have hP := (JP.map hit).sum_one
    have hQ := (JQ.map hit).sum_one
    rw [Fintype.sum_bool] at hP hQ
    have hQ_false : (JQ.map hit).pmf false = 1 - v := by rw [hq] at hQ; linarith
    have hQ_false_pos : 0 < (JQ.map hit).pmf false := by rw [hQ_false]; linarith
    have hP_false_ne : (JP.map hit).pmf false ≠ 0 := by
      intro h0
      have hzero_all : ∀ z : κ × α, hit z = false → JP.pmf z = 0 := by
        intro z hz
        have hle : JP.pmf z ≤ (JP.map hit).pmf false := by
          unfold ProbDist.map
          have h1 := single_le_sum
            (f := fun w : κ × α => if hit w = false then JP.pmf w else 0)
            (fun w _ => by split; exact JP.nonneg w; exact le_rfl)
            (mem_univ z)
          convert (by simpa [hz] using h1) using 2; simp
        exact le_antisymm (h0 ▸ hle) (JP.nonneg z)
      have hQ0 : (JQ.map hit).pmf false = 0 := by
        unfold ProbDist.map
        exact Finset.sum_eq_zero fun z _ => by
          split_ifs with hz
          · exact hAbs z (hzero_all z hz)
          · rfl
      linarith
    have hP_false_pos : 0 < (JP.map hit).pmf false :=
      lt_of_le_of_ne ((JP.map hit).nonneg false) (Ne.symm hP_false_ne)
    dsimp [p]; linarith
  have hb : finiteDivergence (JQ.map hit).pmf (JP.map hit).pmf = binaryDivergence v p := by
    have hP := (JP.map hit).sum_one
    have hQ := (JQ.map hit).sum_one
    rw [Fintype.sum_bool] at hP hQ
    have hP₀ : (JP.map hit).pmf false = 1 - p := by dsimp [p]; linarith
    have hQ₀ : (JQ.map hit).pmf false = 1 - v := by rw [hq] at hQ; linarith
    rw [finiteDivergence, Fintype.sum_bool, hP₀, hQ₀, hq]
    rfl
  have hJ : finiteDivergence JQ.pmf JP.pmf = v * ∑ s, finiteDivergence Q.pmf (P s).pmf := by
    unfold finiteDivergence
    rw [Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro s _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    change v * Q.pmf y * log (v * Q.pmf y / (v * (P s).pmf y)) =
      v * (Q.pmf y * log (Q.pmf y / (P s).pmf y))
    rw [mul_div_mul_left _ _ hv.ne', mul_assoc]
  have h := divergence_dataProcessing' JQ JP hAbs hit
  rw [hb, hJ] at h
  have hh := mul_le_mul_of_nonneg_left
    ((binaryDivergence_reverse_monotone ⟨hv, hv₂⟩ ⟨hp, hp_lt⟩).trans h) hNp.le
  rw [← mul_assoc, hvN, one_mul] at hh
  exact hh

/-! ### Part 2: Full transcript-average reverse-KL upper bound for adaptive trees -/

/-- Reachable transcripts of a blackboard tree on finite inputs. -/
def Blackboard.leaves {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (tree : Blackboard ι α) : Finset (List Bool) :=
  (univ : Finset (ι → α)).image tree.trace

/-- Total mass of all reachable transcripts equals `1` for any product of probability laws. -/
theorem Blackboard.traceMass_sum_leaves {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [Nonempty ι] (tree : Blackboard ι α) (q : ι → α → ℝ) (hq : ∀ i, ∑ x, q i x = 1) :
    ∑ tr ∈ tree.leaves, tree.traceMass q tr = 1 := by
  classical
  unfold Blackboard.traceMass Blackboard.leaves
  simp_rw [← sum_filter]
  rw [Finset.sum_fiberwise_of_maps_to (g := tree.trace)
    (fun z _ => Finset.mem_image_of_mem tree.trace (mem_univ z))]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  simp [hq]

/-- Every reachable transcript has positive null mass. -/
theorem Blackboard.traceMass_null_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} (tree : Blackboard ι (Example n)) {tr : List Bool} (htr : tr ∈ tree.leaves) :
    0 < tree.traceMass (fun _ => nullMass n) tr := by
  classical
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp htr
  unfold Blackboard.traceMass
  have hz_pos : 0 < ∏ i : ι, nullMass n (z i) :=
    prod_pos fun i _ => by unfold nullMass; positivity
  refine hz_pos.trans_le ?_
  have hle := single_le_sum
    (f := fun w : ι → Example n => if tree.trace w = tree.trace z then ∏ i, nullMass n (w i) else 0)
    (fun w _ => by split; exact prod_nonneg fun i _ => nullMass_nonneg n _; exact le_rfl)
    (mem_univ z)
  simpa using hle

/-- Every reachable transcript has positive LPN mass when `η ∈ (0, 1/2)`. -/
theorem Blackboard.traceMass_lpn_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} (tree : Blackboard ι (Example n)) (S : Finset (Fin n)) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) {tr : List Bool} (htr : tr ∈ tree.leaves) :
    0 < tree.traceMass (fun _ => lpnMass S η) tr := by
  classical
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp htr
  unfold Blackboard.traceMass
  have hz_pos : 0 < ∏ i : ι, lpnMass S η (z i) := by
    apply prod_pos; intro i _
    rw [lpnMass_eq_density]
    apply mul_pos (by unfold nullMass; positivity)
    have hρ : 0 < 1 - 2 * η := by linarith [hη.2]
    have hb := (labeledWalsh_bounds S (z i)).1
    nlinarith [hη.1]
  refine hz_pos.trans_le ?_
  have hle := single_le_sum
    (f := fun w : ι → Example n => if tree.trace w = tree.trace z then ∏ i, lpnMass S η (w i) else 0)
    (fun w _ => by
      split
      · exact prod_nonneg fun i _ => lpnMass_nonneg S ⟨hη.1.le, hη.2.le.trans (by norm_num)⟩ _
      · exact le_rfl)
    (mem_univ z)
  simpa using hle

/-- Full transcript-average reverse-KL upper bound for a deterministic adaptive `b`-bit
blackboard tree (Theorem 2 core). -/
theorem Blackboard.reverse_sum_le {n k b m : ℕ} {η : ℝ}
    (hm : 0 < m) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (tree : Blackboard (Fin m) (Example n)) (hdepth : ∀ j, tree.speakerDepth j ≤ b) :
    (∑ S ∈ secrets n k,
      ∑ tr ∈ tree.leaves,
        tree.traceMass (fun _ => nullMass n) tr *
          log (tree.traceMass (fun _ => nullMass n) tr /
               tree.traceMass (fun _ => lpnMass S η) tr)) ≤
      reversePenalty (1 - 2 * η) * (m : ℝ) * F n k b := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let ρ : ℝ := 1 - 2 * η
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ρ]; linarith [hη.2], by dsimp [ρ]; linarith [hη.1]⟩
  let u (S : Finset (Fin n)) (j : Fin m) (tr : List Bool) : ℝ :=
    tree.localMass (fun _ x => nullMass n x * labeledWalsh S x) j tr /
      tree.localMass (fun _ => nullMass n) j tr
  -- Step 1: Decompose reverse KL additively over parties j : Fin m
  have hdecomp (S : Finset (Fin n)) :
      (∑ tr ∈ tree.leaves,
        tree.traceMass (fun _ => nullMass n) tr *
          log (tree.traceMass (fun _ => nullMass n) tr /
               tree.traceMass (fun _ => lpnMass S η) tr)) =
      ∑ j : Fin m, ∑ z : Fin m → Example n,
        (∏ i : Fin m, nullMass n (z i)) * (-log (1 + ρ * u S j (tree.trace z))) := by
    have hlog_split (tr : List Bool) (htr : tr ∈ tree.leaves) :
        log (tree.traceMass (fun _ => nullMass n) tr /
             tree.traceMass (fun _ => lpnMass S η) tr) =
        ∑ j : Fin m, -log (1 + ρ * u S j tr) := by
      have hqpos := tree.traceMass_null_pos htr
      rw [tree.lpnTrace_factorization n S η tr hqpos]
      have hfac_pos (j : Fin m) : 0 < 1 + ρ * u S j tr := by
        have hloc_pos : 0 < tree.localMass (fun _ => nullMass n) j tr := by
          rw [tree.traceMass_eq_prod] at hqpos
          have hnn : ∀ i, 0 ≤ tree.localMass (fun _ => nullMass n) i tr := fun i =>
            sum_nonneg fun x _ => by split; exact nullMass_nonneg n x; exact le_rfl
          by_contra! hle
          have h0 : tree.localMass (fun _ => nullMass n) j tr = 0 := le_antisymm hle (hnn j)
          have hprod0 : ∏ i, tree.localMass (fun _ => nullMass n) i tr = 0 :=
            prod_eq_zero (mem_univ j) h0
          linarith
        have hbound : -tree.localMass (fun _ => nullMass n) j tr ≤
            tree.localMass (fun _ x => nullMass n x * labeledWalsh S x) j tr := by
          unfold Blackboard.localMass
          rw [← Finset.sum_neg_distrib]
          refine sum_le_sum fun x _ => ?_
          split
          · have hb := (labeledWalsh_bounds S x).1
            nlinarith [nullMass_nonneg n x]
          · simp
        have hu_ge : -1 ≤ u S j tr := by
          dsimp [u]
          rw [le_div_iff₀ hloc_pos]
          linarith
        nlinarith [hρ.1, hρ.2]
      have hprod_ne : (∏ j : Fin m, (1 + ρ * u S j tr)) ≠ 0 :=
        (prod_pos fun j _ => hfac_pos j).ne'
      have hdiv : tree.traceMass (fun _ => nullMass n) tr /
          (tree.traceMass (fun _ => nullMass n) tr * ∏ j, (1 + ρ * u S j tr)) =
          (∏ j, (1 + ρ * u S j tr))⁻¹ := by
        field_simp [hqpos.ne', hprod_ne]
      rw [hdiv, log_inv, Real.log_prod (fun j _ => (hfac_pos j).ne'), ← Finset.sum_neg_distrib]
    calc
      ∑ tr ∈ tree.leaves,
          tree.traceMass (fun _ => nullMass n) tr *
            log (tree.traceMass (fun _ => nullMass n) tr /
                 tree.traceMass (fun _ => lpnMass S η) tr)
          = ∑ tr ∈ tree.leaves,
              tree.traceMass (fun _ => nullMass n) tr * ∑ j : Fin m, -log (1 + ρ * u S j tr) :=
            sum_congr rfl fun tr htr => by rw [hlog_split tr htr]
      _ = ∑ j : Fin m, ∑ tr ∈ tree.leaves,
            tree.traceMass (fun _ => nullMass n) tr * (-log (1 + ρ * u S j tr)) := by
            simp_rw [mul_sum]; rw [sum_comm]
      _ = ∑ j : Fin m, ∑ z : Fin m → Example n,
            (∏ i : Fin m, nullMass n (z i)) * (-log (1 + ρ * u S j (tree.trace z))) := by
            apply sum_congr rfl
            intro j _
            unfold Blackboard.traceMass
            simp_rw [sum_mul, ite_mul, zero_mul, ← sum_filter]
            have hrew : ∑ tr ∈ tree.leaves,
                ∑ z ∈ univ.filter (fun z => tree.trace z = tr),
                  (∏ i, nullMass n (z i)) * (-log (1 + ρ * u S j tr)) =
                ∑ tr ∈ tree.leaves,
                ∑ z ∈ univ.filter (fun z => tree.trace z = tr),
                  (∏ i, nullMass n (z i)) * (-log (1 + ρ * u S j (tree.trace z))) := by
              apply sum_congr rfl; intro tr _
              apply sum_congr rfl; intro z hz
              rw [(mem_filter.mp hz).2]
            rw [hrew]
            exact Finset.sum_fiberwise_of_maps_to (g := tree.trace)
              (fun z _ => Finset.mem_image_of_mem tree.trace (mem_univ z)) _
  -- Step 2: For each party j, condition on z_{-j} and apply slice_message + lpnMessage_reverse_bound
  have hparty (j : Fin m) :
      (∑ S ∈ secrets n k, ∑ z : Fin m → Example n,
        (∏ i : Fin m, nullMass n (z i)) * (-log (1 + ρ * u S j (tree.trace z)))) ≤
      reversePenalty ρ * F n k b := by
    -- Split z : Fin m → Example n into (z_rest : {i // i ≠ j} → Example n, x : Example n)
    let splitEquiv : (Fin m → Example n) ≃ (({i : Fin m // i ≠ j} → Example n) × Example n) :=
      { toFun := fun z => (fun i => z i.1, z j)
        invFun := fun p i => if h : i = j then p.2 else p.1 ⟨i, h⟩
        left_inv := fun z => funext fun i => by by_cases h : i = j <;> simp [h]
        right_inv := fun p => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
    have hsplit_sum (f : (Fin m → Example n) → ℝ) :
        ∑ z : Fin m → Example n, f z =
          ∑ r : {i : Fin m // i ≠ j} → Example n, ∑ x : Example n,
            f (Function.update (splitEquiv.symm (r, x)) j x) := by
      symm
      rw [← Fintype.sum_prod_type (f := fun p : ({i : Fin m // i ≠ j} → Example n) × Example n =>
        f (Function.update (splitEquiv.symm (p.1, p.2)) j p.2))]
      refine (Fintype.sum_equiv splitEquiv _ _ (fun z => ?_)).symm
      congr 1
      funext i
      by_cases hi : i = j
      · subst hi; simp [splitEquiv]
      · simp [splitEquiv, hi]
    -- Fix a base point x₀ for constructing the slice z₀ from r
    let x0 : Example n := (fun _ => false, false)
    have hupdate_eq (r : {i : Fin m // i ≠ j} → Example n) (x : Example n) :
        Function.update (splitEquiv.symm (r, x)) j x =
          Function.update (splitEquiv.symm (r, x0)) j x := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [splitEquiv, hi]
    have hprod_split (r : {i : Fin m // i ≠ j} → Example n) (x : Example n) :
        ∏ i : Fin m, nullMass n (Function.update (splitEquiv.symm (r, x0)) j x i) =
          (∏ i : {i : Fin m // i ≠ j}, nullMass n (r i)) * nullMass n x := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_bij (fun i hi => ⟨i, Finset.ne_of_mem_erase hi⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, mem_univ _⟩, rfl⟩)
        (fun i hi => ?_)
      simp [splitEquiv, Finset.ne_of_mem_erase hi]
    -- For fixed r, bound the sum over S and x by reversePenalty ρ * F n k b
    have hslice_bound (r : {i : Fin m // i ≠ j} → Example n) :
        (∑ S ∈ secrets n k, ∑ x : Example n,
          nullMass n x * (-log (1 + ρ * u S j (tree.trace (Function.update (splitEquiv.symm (r, x0)) j x))))) ≤
        reversePenalty ρ * F n k b := by
      let z0 := splitEquiv.symm (r, x0)
      obtain ⟨M, dec, hMdec⟩ := tree.slice_message z0 j (hdepth j)
      -- Show u S j (tree.trace (update z0 j x)) = messageMean (nullMass n) (labeledWalsh S) M (M x)
      -- Wait: dec (M x) = tree.trace (update z0 j x), so M x = M x' implies same trace,
      -- and we can collapse to M' : Example n → Fin (2^b) that is injective on trace values!
      -- Even simpler: define M_canon x = M (choose x' with trace = trace x), or note that
      -- slice_fiber gives: {x' : trace (update z0 j x') = trace (update z0 j x)} = {x' : compatible j x' (trace (update z0 j x))}.
      -- To ensure M_canon has the EXACT same fibers as x ↦ tree.trace (update z0 j x):
      let ftrace : Example n → List Bool := fun x => tree.trace (Function.update z0 j x)
      let fvals : Finset (List Bool) := univ.image ftrace
      have hcard_vals : fvals.card ≤ 2 ^ b := by
        have hsub : fvals ⊆ univ.image dec := by
          intro tr htr
          obtain ⟨x, _, rfl⟩ := mem_image.mp htr
          exact mem_image.mpr ⟨M x, mem_univ _, hMdec x⟩
        calc
          fvals.card ≤ (univ.image dec).card := card_le_card hsub
          _ ≤ (univ : Finset (Fin (2 ^ b))).card := card_image_le
          _ = 2 ^ b := by simp
      let eVals : ↥fvals ↪ Fin (2 ^ b) :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe fvals)).toEmbedding.trans
          ⟨Fin.castLE hcard_vals, Fin.castLE_injective _⟩
      let Mcanon : Example n → Fin (2 ^ b) :=
        fun x => eVals ⟨ftrace x, mem_image_of_mem ftrace (mem_univ x)⟩
      have hMcanon_iff (x x' : Example n) : Mcanon x' = Mcanon x ↔ ftrace x' = ftrace x := by
        simp only [Mcanon, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
      have hfiber (x : Example n) :
          univ.filter (fun x' => Mcanon x' = Mcanon x) =
            univ.filter (fun x' => tree.compatible j x' (ftrace x)) := by
        ext x'
        simp only [mem_filter, mem_univ, true_and, hMcanon_iff]
        have hsf := tree.slice_fiber (Function.update z0 j x) j x'
        rw [Function.update_idem] at hsf
        exact hsf
      have hu_eq (S : Finset (Fin n)) (x : Example n) :
          u S j (ftrace x) = messageMean (nullMass n) (labeledWalsh S) Mcanon (Mcanon x) := by
        dsimp [u, messageMean, messageMoment, messageMass, Blackboard.localMass]
        simp_rw [← sum_filter, hfiber x]
      -- Now for each S, relate the x-sum to finiteDivergence of Mcanon!
      have hS_le (S : Finset (Fin n)) :
          (∑ x : Example n, nullMass n x * (-log (1 + ρ * u S j (ftrace x)))) ≤
            reversePenalty ρ * messageEnergy (nullMass n) (labeledWalsh S) Mcanon := by
        simp_rw [hu_eq S]
        have hfib_sum :
            ∑ x : Example n,
              nullMass n x * (-log (1 + ρ * messageMean (nullMass n) (labeledWalsh S) Mcanon (Mcanon x))) =
            finiteDivergence (messageMass (nullMass n) Mcanon) (messageMass (lpnMass S η) Mcanon) := by
          -- Group by a = Mcanon x
          rw [← Finset.sum_fiberwise_of_maps_to (g := Mcanon) (fun _ _ => mem_univ _)]
          unfold finiteDivergence
          apply sum_congr rfl
          intro a _
          have hconst :
              ∑ x ∈ univ.filter (fun x => Mcanon x = a),
                nullMass n x * (-log (1 + ρ * messageMean (nullMass n) (labeledWalsh S) Mcanon (Mcanon x))) =
              messageMass (nullMass n) Mcanon a *
                (-log (1 + ρ * messageMean (nullMass n) (labeledWalsh S) Mcanon a)) := by
            unfold messageMass
            rw [sum_mul]
            apply sum_congr rfl
            intro x hx
            rw [(mem_filter.mp hx).2]
          rw [hconst, lpnMessage_eq_density]
          by_cases h0 : messageMass (nullMass n) Mcanon a = 0
          · simp [h0]
          · have hp : 0 < 1 + ρ * messageMean (nullMass n) (labeledWalsh S) Mcanon a := by
              have hb := (lpnMessage_bias_bounds S Mcanon a).1
              nlinarith [hρ.1, hρ.2]
            have hdiv : messageMass (nullMass n) Mcanon a /
                (messageMass (nullMass n) Mcanon a *
                  (1 + (1 - 2 * η) * messageMean (nullMass n) (labeledWalsh S) Mcanon a)) =
                (1 + ρ * messageMean (nullMass n) (labeledWalsh S) Mcanon a)⁻¹ := by
              dsimp [ρ]; field_simp [h0, hp.ne']
            rw [hdiv, log_inv]
        rw [hfib_sum]
        exact lpnMessage_reverse_bound S hη Mcanon
      calc
        _ ≤ ∑ S ∈ secrets n k, reversePenalty ρ * messageEnergy (nullMass n) (labeledWalsh S) Mcanon :=
          sum_le_sum fun S _ => hS_le S
        _ = reversePenalty ρ * fourierEnergy k Mcanon := by unfold fourierEnergy; rw [← mul_sum]
        _ ≤ reversePenalty ρ * F n k b :=
          mul_le_mul_of_nonneg_left (fourierEnergy_le_F n k b Mcanon) (reversePenalty_pos hρ).le
    -- Average over r : {i // i ≠ j} → Example n
    have hr_tot : ∑ r : {i : Fin m // i ≠ j} → Example n,
        ∏ i : {i : Fin m // i ≠ j}, nullMass n (r i) = 1 := by
      rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
      simp [nullMass_total]
    have hrewrite :
        (∑ S ∈ secrets n k, ∑ z : Fin m → Example n,
          (∏ i : Fin m, nullMass n (z i)) * (-log (1 + ρ * u S j (tree.trace z)))) =
        ∑ r : {i : Fin m // i ≠ j} → Example n,
          (∏ i : {i : Fin m // i ≠ j}, nullMass n (r i)) *
            ∑ S ∈ secrets n k, ∑ x : Example n,
              nullMass n x * (-log (1 + ρ * u S j (tree.trace (Function.update (splitEquiv.symm (r, x0)) j x)))) := by
      calc
        _ = ∑ S ∈ secrets n k, ∑ r : {i : Fin m // i ≠ j} → Example n, ∑ x : Example n,
              (∏ i : Fin m, nullMass n (Function.update (splitEquiv.symm (r, x0)) j x i)) *
                (-log (1 + ρ * u S j (tree.trace (Function.update (splitEquiv.symm (r, x0)) j x)))) := by
            apply sum_congr rfl; intro S _
            rw [hsplit_sum]
            apply sum_congr rfl; intro r _
            apply sum_congr rfl; intro x _
            rw [hupdate_eq]
        _ = ∑ r : {i : Fin m // i ≠ j} → Example n, ∑ S ∈ secrets n k, ∑ x : Example n,
              (∏ i : {i : Fin m // i ≠ j}, nullMass n (r i)) *
                (nullMass n x * (-log (1 + ρ * u S j (tree.trace (Function.update (splitEquiv.symm (r, x0)) j x))))) := by
            rw [sum_comm]
            apply sum_congr rfl; intro r _
            apply sum_congr rfl; intro S _
            apply sum_congr rfl; intro x _
            rw [hprod_split, mul_assoc]
        _ = _ := by
            apply sum_congr rfl; intro r _
            rw [mul_sum]
            apply sum_congr rfl; intro S _
            rw [mul_sum]
    rw [hrewrite]
    calc
      _ ≤ ∑ r : {i : Fin m // i ≠ j} → Example n,
            (∏ i : {i : Fin m // i ≠ j}, nullMass n (r i)) * (reversePenalty ρ * F n k b) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hslice_bound r)
          (prod_nonneg fun i _ => nullMass_nonneg n _)
      _ = reversePenalty ρ * F n k b := by rw [← sum_mul, hr_tot, one_mul]
  -- Combine Step 1 and Step 2
  simp_rw [hdecomp]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j : Fin m, reversePenalty ρ * F n k b := sum_le_sum fun j _ => hparty j
    _ = reversePenalty ρ * (m : ℝ) * F n k b := by simp; ring

/-- Theorem 2 (Adaptive Interactive Blackboard Lower Bound, public-coin randomized):
Any public-coin interactive `b`-bit blackboard protocol with `m` parties achieving
worst-case recovery probability `≥ 2/3` over all `k`-sparse parities at noise `η ∈ (0, 1/2)`
satisfies `m ≥ d_KL(1/N ‖ 2/3) / (-ln(2η) - (1 - 2η)) * (N / F_b(n, k))`. -/
theorem interactive_lower {n k b m : ℕ} {η : ℝ} {ρR : Type*} [Fintype ρR]
    (hb : 1 ≤ b) (hcount : 2 ≤ n.choose k) (hm : 0 < m)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (pR : ProbDist ρR)
    (trees : ρR → Blackboard (Fin m) (Example n))
    (hdepth : ∀ r j, (trees r).speakerDepth j ≤ b)
    (decode : ρR → List Bool → ↥(secrets n k))
    (hsucc : ∀ S : ↥(secrets n k),
      (∑ r : ρR, ∑ tr ∈ (trees r).leaves,
        if decode r tr = S then
          pR.pmf r * (trees r).traceMass (fun _ => lpnMass S η) tr
        else 0) ≥ (2 / 3 : ℝ)) :
    binaryDivergence (1 / (n.choose k : ℝ)) (2 / 3) / reversePenalty (1 - 2 * η) *
      ((n.choose k : ℝ) / F n k b) ≤ m := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let α := Σ r : ρR, ↥(trees r).leaves
  have hQ_tot (r : ρR) : ∑ tr : ↥(trees r).leaves, (trees r).traceMass (fun _ => nullMass n) tr.1 = 1 := by
    rw [Finset.sum_coe_sort]
    exact (trees r).traceMass_sum_leaves _ (fun _ => nullMass_total n)
  have hP_tot (S : ↥(secrets n k)) (r : ρR) :
      ∑ tr : ↥(trees r).leaves, (trees r).traceMass (fun _ => lpnMass S.1 η) tr.1 = 1 := by
    rw [Finset.sum_coe_sort]
    exact (trees r).traceMass_sum_leaves _ (fun _ => lpnMass_total S.1 η)
  let Q : ProbDist α :=
    ⟨fun z => pR.pmf z.1 * (trees z.1).traceMass (fun _ => nullMass n) z.2.1,
     fun z => mul_nonneg (pR.nonneg z.1) ((trees z.1).traceMass_null_pos z.2.2).le,
     by
       rw [Fintype.sum_sigma]
       simp_rw [← mul_sum, hQ_tot, mul_one, pR.sum_one]⟩
  let P (S : ↥(secrets n k)) : ProbDist α :=
    ⟨fun z => pR.pmf z.1 * (trees z.1).traceMass (fun _ => lpnMass S η) z.2.1,
     fun z => mul_nonneg (pR.nonneg z.1) ((trees z.1).traceMass_lpn_pos S.1 hη z.2.2).le,
     by
       rw [Fintype.sum_sigma]
       simp_rw [← mul_sum, hP_tot, mul_one, pR.sum_one]⟩
  have hac (S : ↥(secrets n k)) : AbsCont Q (P S) := by
    intro z hz
    change pR.pmf z.1 * (trees z.1).traceMass (fun _ => lpnMass S η) z.2.1 = 0 at hz
    have hpos := (trees z.1).traceMass_lpn_pos S.1 hη z.2.2
    have hr : pR.pmf z.1 = 0 := (mul_eq_zero.mp hz).resolve_right hpos.ne'
    change pR.pmf z.1 * (trees z.1).traceMass (fun _ => nullMass n) z.2.1 = 0
    rw [hr, zero_mul]
  let dec' : α → ↥(secrets n k) := fun z => decode z.1 z.2.1
  have hsucc' (S : ↥(secrets n k)) :
      (∑ z : α, if dec' z = S then (P S).pmf z else 0) ≥ (2 / 3 : ℝ) := by
    rw [Fintype.sum_sigma]
    have heq : (∑ r : ρR, ∑ tr : ↥(trees r).leaves, if decode r tr.1 = S then
        pR.pmf r * (trees r).traceMass (fun _ => lpnMass S η) tr.1 else 0) =
      ∑ r : ρR, ∑ tr ∈ (trees r).leaves, if decode r tr = S then
        pR.pmf r * (trees r).traceMass (fun _ => lpnMass S η) tr else 0 := by
      apply sum_congr rfl; intro r _
      exact Finset.sum_coe_sort (trees r).leaves
        (fun tr => if decode r tr = S then pR.pmf r * (trees r).traceMass (fun _ => lpnMass S.1 η) tr else 0)
    rw [heq]
    exact hsucc S
  have hcard : Fintype.card ↥(secrets n k) = n.choose k := by simp
  have hl := uniform_decoding_reverse_lower (hcard.symm ▸ hcount) P Q hac dec' hsucc'
  rw [hcard] at hl
  have hu : ∑ S : ↥(secrets n k), finiteDivergence Q.pmf (P S).pmf ≤
      reversePenalty (1 - 2 * η) * (m : ℝ) * F n k b := by
    have hrew (S : ↥(secrets n k)) :
        finiteDivergence Q.pmf (P S).pmf =
          ∑ r : ρR, pR.pmf r * ∑ tr ∈ (trees r).leaves,
            (trees r).traceMass (fun _ => nullMass n) tr *
              log ((trees r).traceMass (fun _ => nullMass n) tr /
                   (trees r).traceMass (fun _ => lpnMass S η) tr) := by
      unfold finiteDivergence
      rw [Fintype.sum_sigma]
      apply sum_congr rfl; intro r _
      rw [← Finset.sum_coe_sort (trees r).leaves, mul_sum]
      apply sum_congr rfl; intro tr _
      by_cases hr : pR.pmf r = 0
      · simp [Q, P, hr]
      · simp only [Q, P]
        rw [mul_div_mul_left _ _ hr, mul_assoc]
    simp_rw [hrew]
    rw [sum_comm]
    calc
      _ = ∑ r : ρR, pR.pmf r * ∑ S ∈ secrets n k, ∑ tr ∈ (trees r).leaves,
            (trees r).traceMass (fun _ => nullMass n) tr *
              log ((trees r).traceMass (fun _ => nullMass n) tr /
                   (trees r).traceMass (fun _ => lpnMass S η) tr) := by
            apply sum_congr rfl; intro r _
            rw [← mul_sum]
            congr 1
            exact Finset.sum_coe_sort (secrets n k)
              (fun S => ∑ tr ∈ (trees r).leaves,
                (trees r).traceMass (fun _ => nullMass n) tr *
                  log ((trees r).traceMass (fun _ => nullMass n) tr /
                       (trees r).traceMass (fun _ => lpnMass S η) tr))
      _ ≤ ∑ r : ρR, pR.pmf r * (reversePenalty (1 - 2 * η) * (m : ℝ) * F n k b) :=
            sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
              ((trees r).reverse_sum_le hm hη (hdepth r)) (pR.nonneg r)
      _ = reversePenalty (1 - 2 * η) * (m : ℝ) * F n k b := by
            rw [← sum_mul, pR.sum_one, one_mul]
  have h := hl.trans hu
  have hk : k ≤ n := by by_contra! hlt; rw [Nat.choose_eq_zero_of_lt hlt] at hcount; omega
  have hF : 0 < F n k b := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hk hb)
  have hρ : 1 - 2 * η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
  have hpen : 0 < reversePenalty (1 - 2 * η) := reversePenalty_pos hρ
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hpen hF)]
  convert h using 1 <;> ring

/-! ### Part 3: Asymptotics and numerical floor of Theorem 2 -/

/-- `q ↦ d_KL(q ‖ 2/3)` is decreasing on `(0, 1/2]`, so `d_KL(1/N ‖ 2/3) ≥ d_KL(1/2 ‖ 2/3)`
for all `N ≥ 2`. -/
theorem reverseGuessing_ge_two {N : ℝ} (hN : 2 ≤ N) :
    binaryDivergence (1 / 2) (2 / 3) ≤ binaryDivergence (1 / N) (2 / 3) := by
  have hNpos : 0 < N := by linarith
  have hq : 1 / N ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by positivity, (div_le_iff₀ hNpos).2 (by linarith)⟩
  have hderiv : ∀ x ∈ Set.Ioo (1 / N) (1 / 2),
      HasDerivAt (fun t => binaryDivergence t (2 / 3)) (log (x / (2 * (1 - x)))) x := by
    intro x hx
    have hx0 : 0 < x := hq.1.trans hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t => t * log (t / (2 / 3))) (log (x / (2 / 3)) + 1) x := by
      have hlog : HasDerivAt (fun t => log (t / (2 / 3))) (1 / x) x :=
        (((hasDerivAt_id x).div_const (2 / 3 : ℝ)).log (div_pos hx0 (by norm_num)).ne').congr_deriv
          (by simp only [id_eq]; field_simp [hx0.ne'])
      exact ((hasDerivAt_id x).mul hlog).congr_deriv (by simp only [id_eq]; field_simp [hx0.ne'])
    have h2 : HasDerivAt (fun t => (1 - t) * log ((1 - t) / (1 - 2 / 3)))
        (-(log ((1 - x) / (1 / 3)) + 1)) x := by
      have hsub : HasDerivAt (fun t => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun t => log ((1 - t) / (1 - 2 / 3))) (-1 / (1 - x)) x :=
        ((hsub.div_const (1 - 2 / 3 : ℝ)).log (div_pos hx1 (by norm_num)).ne').congr_deriv
          (by field_simp [hx1.ne'])
      refine (hsub.mul hlog).congr_deriv ?_
      rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
      field_simp [hx1.ne']
      ring
    refine (h1.add h2).congr_deriv ?_
    rw [show log (x / (2 / 3)) + 1 + -(log ((1 - x) / (1 / 3)) + 1) =
        log (x / (2 / 3)) - log ((1 - x) / (1 / 3)) by ring,
      ← Real.log_div (div_pos hx0 (by norm_num)).ne' (div_pos hx1 (by norm_num)).ne']
    congr 1; field_simp [hx1.ne']
  have hcont : ContinuousOn (fun t => binaryDivergence t (2 / 3)) (Set.Icc (1 / N) (1 / 2)) := by
    unfold binaryDivergence
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_id.mul (ContinuousOn.log ?_ ?_)
      · exact continuousOn_id.div_const _
      · intro x hx; exact (div_pos (hq.1.trans_le hx.1) (by norm_num)).ne'
    · refine (continuousOn_const.sub continuousOn_id).mul (ContinuousOn.log ?_ ?_)
      · exact (continuousOn_const.sub continuousOn_id).div_const _
      · intro x hx; exact (div_pos (by linarith [hx.2]) (by norm_num)).ne'
  have hanti : AntitoneOn (fun t => binaryDivergence t (2 / 3)) (Set.Icc (1 / N) (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
    · intro x hx; rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      exact Real.log_nonpos (div_nonneg (hq.1.trans hx.1).le (by linarith [hx.2]))
        ((div_le_one (by linarith [hx.2])).2 (by linarith [hx.2]))
  exact hanti ⟨le_rfl, hq.2⟩ ⟨hq.2, le_rfl⟩ hq.2

/-- Numerical floor at `N = 2`: `d_KL(1/2 ‖ 2/3) = ln 3 - (3/2) ln 2 > 0.0588`. -/
theorem reverseGuessing_two_gt : (0.0588 : ℝ) < binaryDivergence (1 / 2) (2 / 3) := by
  rw [reverseGuessing_two]
  have hlog_eq : log 3 - (3 / 2 : ℝ) * log 2 = (1 / 2 : ℝ) * log (9 / 8) := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog_eq]
  have hexp : Real.exp (0.1176 : ℝ) < 9 / 8 := by
    have hb := Real.exp_bound (x := (0.1176 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have hlt : (0.1176 : ℝ) < log (9 / 8) := by
    rw [← Real.log_exp (0.1176 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  linarith

/-- High-noise curvature of `reversePenalty`: `ψ(η) = (1/2) ρ² + O(ρ³)` as `ρ → 0⁺`. -/
theorem reversePenalty_asymp :
    (fun ρ : ℝ => reversePenalty ρ - (1 / 2 : ℝ) * ρ ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ρ : ℝ => ρ ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ρ hρ
  have hρ1 : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ.1, hρ.2.trans (by norm_num)⟩
  -- reversePenalty ρ = ρ² * reverseQuotient (-ρ) and reverseQuotient 0 = 1/2
  have hid : reversePenalty ρ = ρ ^ 2 * reverseQuotient (-ρ) := by
    have h := (reverseQuadratic hρ1 le_rfl).2
    unfold reversePenalty
    rw [h]
    field_simp [hρ.1.ne']
  rw [hid]
  have hdiff : ρ ^ 2 * reverseQuotient (-ρ) - (1 / 2 : ℝ) * ρ ^ 2 =
      ρ ^ 2 * (reverseQuotient (-ρ) - reverseQuotient 0) := by
    rw [reverseQuotient_zero]; ring
  rw [hdiff]
  -- reverseQuotient (-ρ) - reverseQuotient 0 = ∫₀¹ (s/(1-sρ) - s) ds = ρ ∫₀¹ s²/(1-sρ) ds
  have hint_diff : reverseQuotient (-ρ) - reverseQuotient 0 =
      ∫ s in (0 : ℝ)..1, (ρ * s ^ 2 / (1 - s * ρ)) := by
    unfold reverseQuotient
    have hc1 : ContinuousOn (fun s : ℝ => s / (1 + s * -ρ)) (Set.Icc 0 1) :=
      continuousOn_id.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        (fun s hs => (by nlinarith [hs.1, hs.2, hρ.1, hρ.2] : (0 : ℝ) < 1 + s * -ρ).ne')
    have hc2 : ContinuousOn (fun s : ℝ => s / (1 + s * 0)) (Set.Icc 0 1) := by
      have : (fun s : ℝ => s / (1 + s * 0)) = id := funext fun s => by simp
      rw [this]; exact continuousOn_id
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc (by norm_num))
      (hc2.intervalIntegrable_of_Icc (by norm_num))]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hpos : 0 < 1 - s * ρ := by nlinarith [hs.1, hs.2, hρ.1, hρ.2]
    dsimp only
    have : 1 + s * -ρ = 1 - s * ρ := by ring
    rw [this]
    field_simp [hpos.ne']
    ring
  rw [hint_diff]
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, ρ * s ^ 2 / (1 - s * ρ) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    exact div_nonneg (mul_nonneg hρ.1.le (sq_nonneg s)) (by nlinarith [hs.1, hs.2, hρ.1, hρ.2])
  have hle : ∫ s in (0 : ℝ)..1, ρ * s ^ 2 / (1 - s * ρ) ≤ 2 * ρ := by
    have h1 : ∫ s in (0 : ℝ)..1, ρ * s ^ 2 / (1 - s * ρ) ≤ ∫ _s in (0 : ℝ)..1, (2 * ρ : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact ((continuousOn_const.mul (continuousOn_id.pow 2)).div
          (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
          (fun s hs => (by nlinarith [hs.1, hs.2, hρ.1, hρ.2] : (0 : ℝ) < 1 - s * ρ).ne')).intervalIntegrable_of_Icc (by norm_num)
      · exact intervalIntegrable_const
      · intro s hs
        have hpos : 0 < 1 - s * ρ := by nlinarith [hs.1, hs.2, hρ.1, hρ.2]
        have hhalf : (1 / 2 : ℝ) ≤ 1 - s * ρ := by nlinarith [hs.1, hs.2, hρ.1, hρ.2]
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        rw [div_le_iff₀ hpos]
        nlinarith [hρ.1, hhalf, hs2]
    simpa using h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ρ) hnn),
    abs_of_nonneg (pow_nonneg hρ.1.le 3)]
  nlinarith [sq_nonneg ρ]

/-- Asymptotic expansion of `d_KL(1/N ‖ 2/3) = ln 3 - (ln(2N) + 1)/N + O(N⁻²)` as `N → ∞`. -/
theorem reverseGuessing_asymp :
    (fun N : ℝ => binaryDivergence (1 / N) (2 / 3) - (log 3 - (log (2 * N) + 1) / N))
      =O[Filter.atTop] (fun N : ℝ => N⁻¹ ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with N hN
  have hNpos : 0 < N := by linarith
  have h1N : 0 < 1 - 1 / N := by
    have : 1 / N < 1 := (div_lt_one hNpos).2 (by linarith)
    linarith
  have hexact : binaryDivergence (1 / N) (2 / 3) - (log 3 - (log (2 * N) + 1) / N) =
      (1 - 1 / N) * log (1 - 1 / N) + 1 / N := by
    unfold binaryDivergence
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
    have h1 : (1 / N) / (2 / 3 : ℝ) = 3 / (2 * N) := by field_simp [hNpos.ne']
    have h2 : (1 - 1 / N) / (1 / 3 : ℝ) = 3 * (1 - 1 / N) := by ring
    rw [h1, h2, Real.log_div (by norm_num) (by positivity),
      Real.log_mul (by norm_num) h1N.ne']
    ring
  rw [hexact, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg N⁻¹)]
  -- Let t = -1/N ∈ [-1/4, 0). Then (1+t) log(1+t) - t ∈ [0, t²] by forwardQuadratic and log_le_sub_one!
  let t : ℝ := -(1 / N)
  have ht_ge : -1 ≤ t := by dsimp [t]; have : 1 / N ≤ 1 := (div_le_one hNpos).2 (by linarith); linarith
  have hup : (1 + t) * log (1 + t) - t ≤ t ^ 2 := forwardQuadratic ht_ge
  have hlo : 0 ≤ (1 + t) * log (1 + t) - t := by
    -- By log(1/(1+t)) ≤ 1/(1+t) - 1 = -t/(1+t), so -log(1+t) ≤ -t/(1+t), multiply by 1+t > 0!
    have h1t : 0 < 1 + t := by dsimp [t]; linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [log_inv] at h
    have hm := mul_le_mul_of_nonneg_left h h1t.le
    rw [mul_sub, mul_inv_cancel₀ h1t.ne', mul_one] at hm
    linarith
  have heq : (1 - 1 / N) * log (1 - 1 / N) + 1 / N = (1 + t) * log (1 + t) - t := by dsimp [t]; ring
  rw [heq, abs_of_nonneg hlo]
  have ht2 : t ^ 2 = N⁻¹ ^ 2 := by dsimp [t]; ring
  linarith [ht2, sq_nonneg N⁻¹]

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
