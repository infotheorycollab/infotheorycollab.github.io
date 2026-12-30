import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ScalarRenewalInput
import Mathlib.Data.List.OfFn
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovFirstHitLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovRenewalReindex

/-! Independent return blocks map to the scalar renewal convolution,
which reindexes the absolutely summable Markov endpoint reward series. -/

noncomputable section

open MeasureTheory
open scoped ENNReal
open Finset MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The law of a list of the specified number of independent samples. -/
def renewalBlockListPMF {α : Type*} (P : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => P.bind fun a => (renewalBlockListPMF P n).map (List.cons a)

/-- The law has the exact product weights on lists of the prescribed length. -/
theorem renewalBlockListPMF_apply {α : Type*} (P : PMF α) (n : ℕ) (w : List α) :
    renewalBlockListPMF P n w = if w.length = n then (w.map P).prod else 0 := by
  classical
  induction n generalizing w with
  | zero => cases w <;> simp [renewalBlockListPMF, PMF.pure_apply]
  | succ n ih =>
    cases w with
    | nil =>
      simp [renewalBlockListPMF, PMF.bind_apply, PMF.map_apply]
    | cons a w =>
      rw [renewalBlockListPMF, PMF.bind_apply, tsum_eq_single a]
      · have hSingle : ((renewalBlockListPMF P n).map (List.cons a)) (a :: w) =
            renewalBlockListPMF P n w := by
          rw [PMF.map_apply, tsum_eq_single w]
          · simp
          · intro v hv
            simp [Ne.symm hv]
        rw [hSingle, ih]
        simp [mul_ite]
      · intro b hb
        have hNone : ((renewalBlockListPMF P n).map (List.cons b)) (a :: w) = 0 := by
          rw [PMF.map_apply]
          simp [Ne.symm hb]
        simp [hNone]

/-- The sum of a list of independent block costs has the scalar
convolution law used in the scalar renewal input. -/
theorem renewalBlockListPMF_map_sum {α : Type*} (P : PMF α) (cost : α → ℝ) (n : ℕ) :
    (renewalBlockListPMF P n).map (fun w => (w.map cost).sum) =
      scalarRenewalCostPMF (P.map cost) n := by
  induction n with
  | zero => simp [renewalBlockListPMF, scalarRenewalCostPMF, PMF.pure_map]
  | succ n ih =>
    rw [renewalBlockListPMF, scalarRenewalCostPMF, PMF.map_bind, PMF.bind_map]
    congr 1
    funext a
    rw [PMF.map_comp, ← ih]
    simp only [Function.comp_apply]
    rw [PMF.map_comp]
    congr 1

/-- Under the scalar convolution, the expected reward is the sum over
all independent block tuples with the exact product weights. -/
theorem scalarRenewalCost_integral_eq_blocks {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (P : PMF α) (cost : α → ℝ) (n : ℕ) (f : ℝ → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    (∫ y, f y ∂(scalarRenewalCostPMF (P.map cost) n).toMeasure) =
      ∑' w : Fin n → α, (∏ k, (P (w k)).toReal) * f (∑ k, cost (w k)) := by
  letI : MeasurableSpace (List α) := ⊤
  let g := fun w : List α => (w.map cost).sum
  have hg : Measurable g := Measurable.of_discrete
  rw [← renewalBlockListPMF_map_sum, ← PMF.toMeasure_map g _ hg,
    integral_map hg.aemeasurable hf.aestronglyMeasurable]
  have hInt : Integrable (fun w : List α => f (g w)) (renewalBlockListPMF P n).toMeasure :=
    Integrable.of_bound (hf.comp hg).aestronglyMeasurable C
      (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using hC (g w))
  rw [PMF.integral_eq_tsum _ _ hInt]
  let H (w : List α) : ℝ := (renewalBlockListPMF P n w).toReal • f (g w)
  have hSup : H.support ⊆ {w | w.length = n} := by
    intro w hw
    by_contra h
    change w.length ≠ n at h
    apply hw
    simp [H, renewalBlockListPMF_apply, h]
  let hReindex : (Fin n → α) ≃ {w : List α // w.length = n} :=
    Equiv.ofBijective (fun w => ⟨List.ofFn w, List.length_ofFn⟩) (by
      constructor
      · exact fun u v h => List.ofFn_injective (congrArg Subtype.val h)
      · rintro ⟨w, hw⟩
        subst n
        exact ⟨w.get, Subtype.ext (List.ofFn_get w)⟩)
  calc
    _ = ∑' w : {w : List α // w.length = n}, H w.val :=
      (tsum_subtype_eq_of_support_subset hSup).symm
    _ = ∑' w : Fin n → α, H (List.ofFn w) := by
      trans (∑' w : Fin n → α, H (hReindex w).val)
      · exact (Equiv.tsum_eq hReindex (H ∘ Subtype.val)).symm
      · exact tsum_congr fun _ => rfl
    _ = _ := by
      refine tsum_congr fun w => ?_
      simp only [H, g, renewalBlockListPMF_apply, List.length_ofFn, ite_true, smul_eq_mul,
        List.map_ofFn, Function.comp_def, List.prod_ofFn, List.sum_ofFn, ENNReal.toReal_prod]

private theorem hitPathProduct_pos {s : ℕ} (M : PosMarkov s) (i : Fin s) (w : List (Fin s)) :
    0 < transitionPathProduct M i w := by
  induction w generalizing i with
  | nil => simp [transitionPathProduct]
  | cons j w ih => exact mul_pos (M.pos i j) (ih j)

private def returnBlockReward {s : ℕ} (M : PosMarkov s) (j : Fin s) (f : ℝ → ℝ)
    (x : ℝ) (ws : List (ReturnInterior j)) : ℝ :=
  (ws.map (fun w => transitionPathProduct M j (w.val ++ [j]))).prod *
    f (x - (ws.map (fun w => markovWalkCost M j (w.val ++ [j]))).sum)

set_option maxHeartbeats 600000 in
private theorem scalarRenewalSeries_eq_returnLists {s : ℕ} (M : PosMarkov s) (j : Fin s)
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (x : ℝ)
    (hS : Summable (returnBlockReward M j f x)) :
    scalarRenewalSeries (firstReturnCostPMF M j) f x = ∑' ws, returnBlockReward M j f x ws := by
  letI : MeasurableSpace (ReturnInterior j) := ⊤
  let p := positiveHitInteriorPMF M j j
  let cost (w : ReturnInterior j) := markovWalkCost M j (w.val ++ [j])
  let e : List (ReturnInterior j) ≃ Σ n, Fin n → ReturnInterior j := List.equivSigmaTuple
  let G (w : Σ n, Fin n → ReturnInterior j) := returnBlockReward M j f x (e.symm w)
  have hG : Summable G := e.symm.summable_iff.mpr hS
  have hSlice (n : ℕ) : Summable (fun w : Fin n → ReturnInterior j => G ⟨n, w⟩) :=
    hG.comp_injective fun _ _ h => heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2
  calc
    _ = ∑' n, ∫ y, f (x - y) ∂(scalarRenewalCostPMF (p.map cost) n).toMeasure := by
      rw [scalarRenewalSeries, ← positiveHitInteriorPMF_return_cost_map M j]
    _ = ∑' u, G u := by
      rw [hG.tsum_sigma' hSlice]
      refine tsum_congr fun n => ?_
      have hIntegral := scalarRenewalCost_integral_eq_blocks p cost n (fun y => f (x - y))
        (hf.measurable.comp (measurable_const.sub measurable_id)) C (fun y => hC (x - y))
      change _ = ∑' w : Fin n → ReturnInterior j, returnBlockReward M j f x (List.ofFn w)
      rw [hIntegral]
      refine tsum_congr fun w => ?_
      simp only [p, cost, positiveHitInteriorPMF_apply_real, returnBlockReward, List.map_ofFn,
        List.prod_ofFn, List.sum_ofFn, Function.comp_def]
    _ = _ := Equiv.tsum_eq e.symm (returnBlockReward M j f x)

private theorem joinReturnBlocks_ends {s : ℕ} (j : Fin s) (blocks : List (List (Fin s)))
    (h : blocks ≠ []) : ∃ w, joinReturnBlocks j blocks = w ++ [j] := by
  induction blocks with
  | nil => exact (h rfl).elim
  | cons a ws ih =>
    by_cases hws : ws = []
    · subst ws
      exact ⟨a, by simp [joinReturnBlocks]⟩
    · obtain ⟨w, hw⟩ := ih hws
      refine ⟨(a ++ [j]) ++ w, ?_⟩
      change (a ++ [j]) ++ joinReturnBlocks j ws = _
      simp only [hw, List.append_assoc]

set_option maxHeartbeats 600000 in
/-- The full Markov renewal sum consists of its initial reward and, for
each endpoint, the scalar return renewal sum averaged over first hits. -/
theorem renewalSeries_eq_firstHit_scalar {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (hf : IsExpDecayReward f) (i : Fin s) (x : ℝ) :
    renewalSeries M f i x = f i x + ∑ j, ∑' a : ReturnInterior j,
      transitionPathProduct M i (a.val ++ [j]) *
        scalarRenewalSeries (firstReturnCostPMF M j) (f j)
          (x - markovWalkCost M i (a.val ++ [j])) := by
  obtain ⟨C, c, hC, hc, hBound⟩ := hf.2
  have hC' (j : Fin s) (y : ℝ) : |f j y| ≤ C := by
    refine (hBound j y).trans ?_
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _))) hC).trans_eq (mul_one C)
  have hPath : Summable (markovPathReward M f i x) := Summable.of_norm
    (by simpa only [Real.norm_eq_abs] using (renewalSeries_eq_path_tsum M f hf i x).1)
  rw [renewalSeries_eq_hitReturn_sums M f hf i x]
  refine congrArg (f i x + ·) (Finset.sum_congr rfl fun j _ => ?_)
  let e := (hitReturnBlocksEquiv j).trans (positiveReturnWalkEquiv j)
  let W (a : ReturnInterior j) := transitionPathProduct M i (a.val ++ [j])
  let v (a : ReturnInterior j) := x - markovWalkCost M i (a.val ++ [j])
  let G (u : ReturnInterior j × List (ReturnInterior j)) :=
    W u.1 * returnBlockReward M j (f j) (v u.1) u.2
  have hEnd : Summable (fun w : List (Fin s) => markovPathReward M f i x (w ++ [j])) :=
    hPath.comp_injective (List.append_left_injective [j])
  have hRewrite (u : ReturnInterior j × List (ReturnInterior j)) :
      markovPathReward M f i x (e u ++ [j]) = G u := by
    have hLast : e u ++ [j] = joinReturnBlocks j (u.1.val :: u.2.map Subtype.val) := by
      change (joinReturnBlocks j (u.1.val :: u.2.map Subtype.val)).dropLast ++ [j] = _
      obtain ⟨w, hw⟩ := joinReturnBlocks_ends j _ (List.cons_ne_nil _ _)
      rw [hw, List.dropLast_concat]
    have hLastD : (e u ++ [j]).getLastD i = j := List.getLastD_concat
    rw [markovPathReward, hLastD, hLast]
    have h := firstHitBlocks_products M i j u.1.val (u.2.map Subtype.val)
    simp only [h.1, h.2, List.map_map, Function.comp_def, G, W, returnBlockReward, v,
      sub_sub, mul_assoc]
  have hG : Summable G := (e.summable_iff.mpr hEnd).congr hRewrite
  have hSlice (a : ReturnInterior j) : Summable
      (fun ws : List (ReturnInterior j) => G (a, ws)) :=
    hG.comp_injective fun u v h => (Prod.mk.inj h).2
  have hR (a : ReturnInterior j) : Summable (returnBlockReward M j (f j) (v a)) := by
    have hW : W a ≠ 0 := (hitPathProduct_pos M i _).ne'
    refine ((hSlice a).mul_left (W a)⁻¹).congr fun ws => ?_
    simp [G, hW]
  have hSplit : (∑' u, G u) = ∑' a : ReturnInterior j, W a *
      scalarRenewalSeries (firstReturnCostPMF M j) (f j) (v a) := by
    rw [hG.tsum_prod' hSlice]
    refine tsum_congr fun a => ?_
    simp only [G, tsum_mul_left, scalarRenewalSeries_eq_returnLists M j (f j) (hf.1 j) C (hC' j) (v a) (hR a)]
  convert hSplit using 1
  · refine tsum_congr fun u => ?_
    simp only [G, W, returnBlockReward, v, sub_sub, mul_assoc]

private def returnListConsEquiv (α : Type*) : (Unit ⊕ (α × List α)) ≃ List α where
  toFun := fun u => Sum.elim (fun _ => []) (fun p => p.1 :: p.2) u
  invFun := fun
    | [] => Sum.inl ()
    | a :: w => Sum.inr (a, w)
  left_inv := by
    rintro (u | ⟨a, w⟩)
    · cases u
      rfl
    · rfl
  right_inv := by intro w; cases w <;> rfl

private theorem returnBlockReward_eq_positivePath {s : ℕ} (M : PosMarkov s) (j : Fin s)
    (f : ℝ → ℝ) (x : ℝ) (u : ReturnInterior j × List (ReturnInterior j)) :
    let e := (hitReturnBlocksEquiv j).trans (positiveReturnWalkEquiv j)
    returnBlockReward M j f x (u.1 :: u.2) =
      transitionPathProduct M j (e u ++ [j]) * f (x - markovWalkCost M j (e u ++ [j])) := by
  let e := (hitReturnBlocksEquiv j).trans (positiveReturnWalkEquiv j)
  change _ = transitionPathProduct M j (e u ++ [j]) * f (x - markovWalkCost M j (e u ++ [j]))
  have hLast : e u ++ [j] = joinReturnBlocks j (u.1.val :: u.2.map Subtype.val) := by
    change (joinReturnBlocks j (u.1.val :: u.2.map Subtype.val)).dropLast ++ [j] = _
    obtain ⟨w, hw⟩ := joinReturnBlocks_ends j _ (List.cons_ne_nil _ _)
    rw [hw, List.dropLast_concat]
  rw [hLast]
  have h := firstHitBlocks_products M j j u.1.val (u.2.map Subtype.val)
  rw [h.1, h.2]
  simp only [returnBlockReward, List.map_cons, List.prod_cons, List.sum_cons, List.map_map,
    Function.comp_def, mul_assoc]

def endpointReward {s : ℕ} (j : Fin s) (f : ℝ → ℝ) (i : Fin s) (x : ℝ) : ℝ :=
  if i = j then f x else 0

private theorem endpointReward_expDecay {s : ℕ} (j : Fin s) (f : ℝ → ℝ) (hf : Continuous f)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hBound : ∀ x, |f x| ≤ C * Real.exp (-c * |x|)) :
    IsExpDecayReward (endpointReward j f) := by
  refine ⟨fun i => ?_, C, c, hC, hc, fun i x => ?_⟩
  · change Continuous (fun x : ℝ => if i = j then f x else 0)
    by_cases hi : i = j
    · simpa only [ite_eq_left hi] using hf
    · simpa only [ite_eq_right hi] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · by_cases hi : i = j
    · simpa only [endpointReward, ite_eq_left hi] using hBound x
    · simp only [endpointReward, ite_eq_right hi, abs_zero]
      positivity

set_option maxHeartbeats 600000 in
/-- The scalar return renewal equals the Markov renewal of a reward
supported only on the return state. -/
theorem scalarReturnRenewal_eq_markov_endpoint {s : ℕ} (M : PosMarkov s) (j : Fin s)
    (f : ℝ → ℝ) (hf : Continuous f) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hBound : ∀ x, |f x| ≤ C * Real.exp (-c * |x|)) (x : ℝ) :
    scalarRenewalSeries (firstReturnCostPMF M j) f x = renewalSeries M (endpointReward j f) j x := by
  let F := endpointReward j f
  let e := (hitReturnBlocksEquiv j).trans (positiveReturnWalkEquiv j)
  let eL := returnListConsEquiv (ReturnInterior j)
  let G (w : List (Fin s)) := transitionPathProduct M j (w ++ [j]) *
    f (x - markovWalkCost M j (w ++ [j]))
  have hExp : IsExpDecayReward F := endpointReward_expDecay j f hf hC hc hBound
  have hPaths : Summable (markovPathReward M F j x) := Summable.of_norm
    (by simpa only [Real.norm_eq_abs] using (renewalSeries_eq_path_tsum M F hExp j x).1)
  have hEnd : Summable G := by
    have hRestr : Summable (fun w : List (Fin s) => markovPathReward M F j x (w ++ [j])) :=
      hPaths.comp_injective (List.append_left_injective [j])
    refine hRestr.congr fun w => ?_
    simp only [markovPathReward, G, F, endpointReward, List.getLastD_concat, ite_true]
  have hPair : Summable (fun u : ReturnInterior j × List (ReturnInterior j) =>
      returnBlockReward M j f x (u.1 :: u.2)) :=
    (e.summable_iff.mpr hEnd).congr fun u => (returnBlockReward_eq_positivePath M j f x u).symm
  have hNil : Summable (fun u : Unit => returnBlockReward M j f x (eL (.inl u))) :=
    (hasSum_fintype _).summable
  have hSum : Summable (returnBlockReward M j f x) :=
    eL.summable_iff.mp (Summable.sum _ hNil hPair)
  have hC' (y : ℝ) : |f y| ≤ C :=
    (hBound y).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _))) hC).trans_eq (mul_one C))
  rw [scalarRenewalSeries_eq_returnLists M j f hf C hC' x hSum,
    ← Equiv.tsum_eq eL (returnBlockReward M j f x), Summable.tsum_sum hNil hPair,
    tsum_fintype (fun u : Unit => returnBlockReward M j f x (eL (.inl u))),
    renewalSeries_eq_endpoint_sums M F hExp j x]
  have hPos : (∑' u : ReturnInterior j × List (ReturnInterior j), returnBlockReward M j f x (u.1 :: u.2)) =
      ∑' w, G w := by
    rw [← Equiv.tsum_eq e G]
    exact tsum_congr (returnBlockReward_eq_positivePath M j f x)
  change (∑ _ : Unit, returnBlockReward M j f x []) +
    (∑' u : ReturnInterior j × List (ReturnInterior j), returnBlockReward M j f x (u.1 :: u.2)) = _
  rw [hPos, Finset.sum_eq_single j]
  · simp [returnBlockReward, F, endpointReward, G]
  · intro l _ hl
    simp [F, endpointReward, hl]
  · simp

/-- The scalar first-return renewal sum is uniformly bounded for the
exponentially decaying rewards in the manuscript. -/
theorem scalarReturnRenewal_uniform_bound {s : ℕ} (M : PosMarkov s) (j : Fin s)
    (f : ℝ → ℝ) (hf : Continuous f) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hBound : ∀ x, |f x| ≤ C * Real.exp (-c * |x|)) :
    ∃ B : ℝ, ∀ x, |scalarRenewalSeries (firstReturnCostPMF M j) f x| ≤ B := by
  let F := endpointReward j f
  have hExp : IsExpDecayReward F := endpointReward_expDecay j f hf hC hc hBound
  obtain ⟨C', c', hC', hc', hB'⟩ := hExp.2
  refine ⟨2 * C' / (1 - Real.exp (c' * Real.log M.pMax)), fun x => ?_⟩
  rw [scalarReturnRenewal_eq_markov_endpoint M j f hf hC hc hBound]
  obtain ⟨hS, hB⟩ := markovRenewal_abs_series_bound M F j x hC' hc' hB'
  refine le_trans ?_ hB
  simpa only [renewalSeries, Real.norm_eq_abs] using norm_tsum_le_tsum_norm
    (show Summable (fun n => ‖(renewalOp M)^[n] F j x‖) from by
      simpa only [Real.norm_eq_abs] using hS)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
