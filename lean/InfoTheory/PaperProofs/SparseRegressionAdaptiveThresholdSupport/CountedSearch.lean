import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Counted
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.SmallSupportRecovery

/-! Operation counts of the two search procedures in Theorem 3: exhaustive minimum-residual search
(`O(n k p^k)`) and the enumeration algorithm (`O(n p^14)`). -/

open Real Finset Filter
open scoped Topology

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open Counted

variable {n p : ℕ}

/-! ### Exhaustive search -/

/-- `y - X 1_T` from the `|T|` columns in `T`. -/
def subsetResidualC (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (T : Finset (Fin p)) : Counted (Obs n) := do
  let r ← tab fun i => do
    let s ← total (fun j => touch 1 (X i j)) T.toList
    sub (y i) s
  pure (WithLp.toLp 2 r)

theorem subsetResidualC_val (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (T : Finset (Fin p)) :
    (subsetResidualC X y T).val = screeningResidual X y T := by
  ext i
  simp [subsetResidualC, total_finset_val, screeningResidual, Matrix.mulVec, dotProduct, regressionIndicator]

theorem subsetResidualC_cost (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (T : Finset (Fin p)) :
    (subsetResidualC X y T).cost ≤ n * (2*T.card + 1) := by
  unfold subsetResidualC
  rw [cost_bind, cost_pure, add_zero]
  refine (tab_cost_le (c := 2*T.card+1) fun i => ?_).trans (by rw [Fintype.card_fin])
  have h := total_cost_le (f := fun j => touch 1 (X i j)) (c := 1) (fun j => le_rfl) T.toList
  rw [length_toList] at h
  simp only [cost_bind, sub_cost]; omega

/-- The candidate `T` with its residual norm. Producing `T` is charged `k` index operations. Only sets of
size `k` are ever passed; the guard keeps the count uniform. -/
def exhaustiveCandidate (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (T : Finset (Fin p)) :
    Counted (Option (Finset (Fin p) × ℝ)) :=
  if T.card = k then do
    let T' ← touch k T
    let r ← subsetResidualC X y T'
    let e ← normC r
    pure (some (T', e))
  else pure none

/-- Exhaustive minimum-residual search over the weight-`k` binary vectors. -/
def exhaustiveC (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) : Counted (Finset (Fin p)) := do
  let best ← argmin (exhaustiveCandidate k X y) (univ.powersetCard k).toList
  pure ((best.map Prod.fst).getD ∅)

theorem exhaustiveCandidate_val {k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) {T : Finset (Fin p)}
    (hT : T.card = k) : (exhaustiveCandidate k X y T).val = some (T, ‖screeningResidual X y T‖) := by
  simp [exhaustiveCandidate, hT, subsetResidualC_val, normC_val]

theorem exhaustiveCandidate_cost {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n)
    (T : Finset (Fin p)) : (exhaustiveCandidate k X y T).cost ≤ 7*(n*k) := by
  unfold exhaustiveCandidate
  split_ifs with hT
  · simp only [cost_bind, touch_cost, touch_val, cost_pure]
    have h1 := subsetResidualC_cost X y T
    have h2 := normC_cost (subsetResidualC X y T).val
    have e1 : n ≤ n*k := Nat.le_mul_of_pos_right n hk
    have e2 : k ≤ n*k := Nat.le_mul_of_pos_left k hn
    have e3 : n*(2*T.card+1) = 2*(n*k) + n := by rw [hT]; ring
    omega
  · simp

/-- Theorem 3(b), runtime: exhaustive search returns a minimum-residual vector with at most `8 n k p^k`
operations, for every input. -/
theorem exhaustive_runtime {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Obs n) : MinResidual k X y (exhaustiveC k X y).val ∧ (exhaustiveC k X y).cost ≤ 8*(n*k*p^k) := by
  constructor
  · simp only [exhaustiveC, val_bind, val_pure]
    have hmem (T : Finset (Fin p)) : T ∈ (univ.powersetCard k).toList ↔ T.card = k := by simp
    rcases argmin_spec (exhaustiveCandidate k X y) (univ.powersetCard k).toList with ⟨-, h2⟩ | ⟨T, hT, x, h1, h2, h3⟩
    · obtain ⟨T, hT, -⟩ := exists_minResidual hkp X y
      have := h2 T ((hmem T).mpr hT)
      rw [exhaustiveCandidate_val X y hT] at this; cases this
    · have hTc := (hmem T).mp hT
      rw [exhaustiveCandidate_val X y hTc] at h1
      have hx := Option.some.inj h1
      rw [h2, ← hx]
      refine ⟨hTc, fun T' hT' => ?_⟩
      have := h3 T' ((hmem T').mpr hT') _ (exhaustiveCandidate_val X y hT')
      rw [← hx] at this; exact this
  · simp only [exhaustiveC, cost_bind, cost_pure, add_zero]
    have h := argmin_cost_le (exhaustiveCandidate_cost hk hn X y) (univ.powersetCard k).toList
    rw [length_toList, card_powersetCard, card_univ, Fintype.card_fin] at h
    have h1 : p.choose k ≤ p^k := Nat.choose_le_pow p k
    have h2 : 1 ≤ n*k := Nat.mul_pos hn hk
    calc _ ≤ _ := h
      _ ≤ p^k * (8*(n*k)) := Nat.mul_le_mul h1 (by omega)
      _ = _ := by ring

/-! ### The enumeration algorithm -/

/-- Keep the candidate `u` with its residual norm when its weight `m` equals `k`. -/
def keepC (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) (m : ℕ) :
    Counted (Option ((Fin p → ℝ) × ℝ)) :=
  if m = k then do
    let r ← residualC X y u
    let e ← normC r
    pure (some (u, e))
  else pure none

/-- One branch of the enumeration. -/
def branchC (k : ℕ) (t : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (W : Finset (Fin p)) :
    Counted (Option ((Fin p → ℝ) × ℝ)) := do
  let W' ← touch p W
  let q ← roundC t X y W'
  let u ← loop (cleanupC X y) (cleanupSteps p) (regressionIndicator q.1)
  let m ← touch (2*p) (weight u)
  keepC k X y u m

/-- List level `b - 2v` and list cap `k e^{4L/√k}`. -/
def listParamsC (p k : ℕ) : Counted (ℝ × ℝ) := do
  let q ← div p k
  let L ← ln q
  let d ← mul 2 L
  let b ← root d
  let w ← div L k
  let v ← root w
  let v2 ← mul 2 v
  let lvl ← sub b v2
  let s ← root k
  let x ← div L s
  let x4 ← mul 4 x
  let e ← expo x4
  let cap ← mul k e
  pure (lvl, cap)

/-- The indices with a positive test result. -/
def selected (b : Fin p → Bool) : Finset (Fin p) := univ.filter fun j => b j = true

/-- The search over the `s₀`-subsets of the list, run only when the list cap holds. -/
def searchC (k : ℕ) (t : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (Ls : Finset (Fin p)) (g : Bool) :
    Counted (Fin p → ℝ) :=
  if g = true then do
    let s0 ← touch (enumerationSize k) (enumerationSize k)
    let best ← argmin (branchC k t X y) (Ls.powersetCard s0).toList
    pure ((best.map Prod.fst).getD 0)
  else pure 0

/-- The enumeration algorithm as an operation-counted program. -/
def enumerationC (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) : Counted (Fin p → ℝ) := do
  let z ← vanishesC y
  if z = true then pure 0 else do
    let q ← listParamsC p k
    let t ← thresholdC p k
    let m ← normC y
    let c ← mul q.1 m
    let s ← scoresC X y
    let b ← tab fun j => le c (s j)
    let Ls ← touch (2*p) (selected b)
    let g ← le (Ls.card : ℝ) q.2
    searchC k t X y Ls g

theorem listParamsC_val (p k : ℕ) : (listParamsC p k).val = (parB p k - 2 * parV p k, listCap p k) := by
  simp [listParamsC, parB, parV, listCap, parL]

theorem listParamsC_cost (p k : ℕ) : (listParamsC p k).cost = 13 := by simp [listParamsC]

theorem branchC_val (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (W : Finset (Fin p)) :
    (branchC k (parT p k) X y W).val = if weight (enumerationBranch k X y W) = k then
      some (enumerationBranch k X y W, ‖y - designApply X (enumerationBranch k X y W)‖) else none := by
  have hu : (loop (cleanupC X y) (cleanupSteps p) (regressionIndicator (roundC (parT p k) X y W).val.1)).val =
      enumerationBranch k X y W := by
    rw [loop_val (cleanupC_val X y), (roundC_val (parT p k) X y W).1]; rfl
  simp only [branchC, val_bind, touch_val, hu]
  unfold keepC
  split_ifs with h
  · simp only [val_bind, val_pure, residualC_val, normC_val]
  · rfl

theorem branchC_cost (hn : 1 ≤ n) (hp : 1 ≤ p) (k : ℕ) (t : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n)
    (W : Finset (Fin p)) : (branchC k t X y W).cost ≤ (24 + 9*cleanupSteps p)*(n*p) := by
  simp only [branchC, cost_bind, touch_cost, touch_val]
  have h1 := roundC_cost hn hp t X y W
  have h2 := loop_cost_le (cleanupC_cost hn hp X y) (cleanupSteps p) (regressionIndicator (roundC t X y W).val.1)
  set u := (loop (cleanupC X y) (cleanupSteps p) (regressionIndicator (roundC t X y W).val.1)).val
  have hnp : 1 ≤ n*p := Nat.mul_pos hn hp
  have hnp1 : n ≤ n*p := Nat.le_mul_of_pos_right n hp
  have hnp2 : p ≤ n*p := Nat.le_mul_of_pos_left p hn
  have h3 : cleanupSteps p * (8*(n*p)+1) ≤ 9*cleanupSteps p*(n*p) := by nlinarith
  have h4 : (keepC k X y u (weight u)).cost ≤ 2*(n*p) + 3*n + 1 := by
    unfold keepC
    split_ifs
    · simp only [cost_bind, cost_pure]
      have h5 := residualC_cost X y u
      have h6 := normC_cost (residualC X y u).val
      have e1 : n*(2*p+1) = 2*(n*p) + n := by ring
      omega
    · simp
  have e2 : (24 + 9*cleanupSteps p)*(n*p) = 24*(n*p) + 9*cleanupSteps p*(n*p) := by ring
  rw [e2]
  have h7 : (24 + 9*cleanupSteps p)*(n*p) = 24*(n*p) + 9*cleanupSteps p*(n*p) := e2
  omega

theorem selected_list (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) :
    selected (fun j => (le ((parB p k - 2*parV p k) * ‖y‖) (columnScore X y j)).val) = candidateList k X y := by
  ext j; simp [candidateList, selected]

/-- The program returns an output of the enumeration algorithm. -/
theorem enumerationC_val (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) :
    IsEnumerationOutput k X y (enumerationC k X y).val := by
  classical
  unfold IsEnumerationOutput enumerationC
  simp only [val_bind]
  by_cases h0 : y = 0
  · rw [if_pos (Or.inl h0), if_pos ((vanishesC_val y).mpr h0)]; rfl
  have hz : ¬ (vanishesC y).val = true := fun h => h0 ((vanishesC_val y).mp h)
  rw [if_neg hz]
  simp only [val_bind, listParamsC_val, thresholdC_val, normC_val, scoresC_val, mul_val, tab_val, touch_val]
  rw [selected_list]
  unfold searchC
  by_cases hc : listCap p k < (candidateList k X y).card
  · have hg : ¬ (le ((candidateList k X y).card : ℝ) (listCap p k)).val = true := by
      rw [le_val]; exact not_le.mpr hc
    rw [if_pos (Or.inr hc), if_neg hg]; rfl
  · have hg : (le ((candidateList k X y).card : ℝ) (listCap p k)).val = true := by
      rw [le_val]; exact not_lt.mp hc
    rw [if_neg (not_or.mpr ⟨h0, hc⟩), if_pos hg]
    simp only [val_bind, val_pure, touch_val]
    rcases argmin_spec (branchC k (parT p k) X y) ((candidateList k X y).powersetCard (enumerationSize k)).toList with
      ⟨h1, h2⟩ | ⟨W, hW, x, h1, h2, h3⟩
    · right
      refine ⟨fun W hW hw => ?_, by rw [h1]; rfl⟩
      have := h2 W (mem_toList.mpr hW)
      rw [branchC_val, if_pos hw] at this; cases this
    · left
      rw [branchC_val] at h1
      split_ifs at h1 with hw
      have hx := Option.some.inj h1
      refine ⟨W, mem_toList.mp hW, hw, by rw [h2, ← hx]; rfl, fun W' hW' hw' => ?_⟩
      have h4 := h3 W' (mem_toList.mpr hW') _ (by rw [branchC_val, if_pos hw'])
      rw [h2, ← hx]
      rw [← hx] at h4
      exact h4

/-- Operation count in terms of a bound `M` on the number of branches. -/
theorem enumerationC_cost (hn : 1 ≤ n) (hp : 1 ≤ p) {k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) {M : ℕ}
    (hM : ((candidateList k X y).card : ℝ) ≤ listCap p k →
      (candidateList k X y).card.choose (enumerationSize k) ≤ M) :
    (enumerationC k X y).cost ≤ 40*(n*p) + enumerationSize k + M * ((25 + 9*cleanupSteps p)*(n*p)) := by
  classical
  have hnp : 1 ≤ n*p := Nat.mul_pos hn hp
  have hnp1 : n ≤ n*p := Nat.le_mul_of_pos_right n hp
  have hnp2 : p ≤ n*p := Nat.le_mul_of_pos_left p hn
  have hz := vanishesC_cost y
  unfold enumerationC
  simp only [cost_bind]
  split_ifs with h0
  · rw [cost_pure]; omega
  simp only [cost_bind, listParamsC_val, listParamsC_cost, thresholdC_val, thresholdC_cost, normC_val, scoresC_val, mul_val,
    mul_cost, tab_val, touch_val, touch_cost, le_cost]
  rw [selected_list]
  have h1 := normC_cost y
  have h2 := scoresC_cost X y
  have h3 := tab_cost_le (f := fun j => le ((parB p k - 2*parV p k) * ‖y‖) (columnScore X y j)) (c := 1) fun j => le_rfl
  rw [Fintype.card_fin] at h3
  have e2 : p*(2*n) = 2*(n*p) := by ring
  have h4 : (searchC k (parT p k) X y (candidateList k X y)
      (le ((candidateList k X y).card : ℝ) (listCap p k)).val).cost ≤
      enumerationSize k + M * ((25 + 9*cleanupSteps p)*(n*p)) := by
    unfold searchC
    split_ifs with hg
    · simp only [cost_bind, cost_pure, touch_cost, touch_val, add_zero]
      have h5 := argmin_cost_le (branchC_cost hn hp k (parT p k) X y)
        ((candidateList k X y).powersetCard (enumerationSize k)).toList
      rw [length_toList, card_powersetCard] at h5
      refine Nat.add_le_add_left (h5.trans (Nat.mul_le_mul (hM ((le_val _ _).mp hg)) ?_)) _
      have e3 : (25 + 9*cleanupSteps p)*(n*p) = (24 + 9*cleanupSteps p)*(n*p) + n*p := by ring
      omega
    · simp
  omega

/-- The number of branches is at most `p^{12.5}` for all large `p`. -/
theorem branch_count {k : ℕ → ℕ} (h : SmallRegime k) : ∀ᶠ p in atTop, ∀ m : ℕ, (m:ℝ) ≤ listCap p (k p) →
    (m.choose (enumerationSize (k p)) : ℝ) ≤ (p:ℝ)^(12.5:ℝ) := by
  have hkR : Tendsto (fun p => (k p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.top
  have hs := tendsto_sqrt_atTop.comp hkR
  filter_upwards [h.top.eventually_ge_atTop 64, hs.eventually_ge_atTop 40, h.le, h.L_top.eventually_ge_atTop 40000,
    (parEll_tendsto h.L_top).eventually_ge_atTop 1, eventually_ge_atTop 1,
    (ell_pow_div_sqrtL h.L_top 1).eventually (gt_mem_nhds (show (0:ℝ) < 1/40 by norm_num))]
    with p hk hsk hle hL hl hp hlL m hm
  change 40 ≤ √(k p : ℝ) at hsk
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hk1 : (64:ℝ) ≤ k p := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k p := by linarith
  have hL0 : 0 < parL p (k p) := by linarith
  have hsL : 0 < √(parL p (k p)) := sqrt_pos.mpr hL0
  have hsk0 : 0 < √(k p : ℝ) := by linarith
  set x := parL p (k p) / √(k p : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hkL : (k p : ℝ) ≤ parL p (k p) := hle.trans (div_le_self hL0.le hl)
  have hlogk0 : 0 ≤ log (k p : ℝ) := log_nonneg (by linarith)
  have hlogk : log (k p : ℝ) ≤ parEll p (k p) := log_le_log hk0 hkL
  have hLlog : parL p (k p) ≤ log p := by
    unfold parL; exact log_le_log (by positivity) (div_le_self hpR.le (by linarith))
  rw [pow_one, div_lt_iff₀ hsL] at hlL
  have hs0 : (enumerationSize (k p) : ℝ) ≤ 3 * √(k p : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  -- `s₀ (ln k + 4L/√k) ≤ 12.5 ln p`
  have hexp : (enumerationSize (k p) : ℝ) * (log (k p) + 4*x) ≤ log p * 12.5 := by
    have hxs : √(k p : ℝ) * x = parL p (k p) := by rw [hx]; field_simp
    have h1 : (enumerationSize (k p) : ℝ) * (log (k p) + 4*x) ≤ (3 * √(k p : ℝ) + 1) * (log (k p) + 4*x) :=
      mul_le_mul_of_nonneg_right hs0 (by positivity)
    have h2 : x ≤ parL p (k p) / 40 := div_le_div_of_nonneg_left hL0.le (by norm_num) hsk
    have h3 : √(k p : ℝ) * log (k p) ≤ parL p (k p) / 40 := by
      have h4 : √(k p : ℝ) ≤ √(parL p (k p)) := sqrt_le_sqrt hkL
      calc _ ≤ √(parL p (k p)) * parEll p (k p) := mul_le_mul h4 hlogk hlogk0 hsL.le
        _ ≤ √(parL p (k p)) * (1/40 * √(parL p (k p))) := mul_le_mul_of_nonneg_left hlL.le hsL.le
        _ = _ := by rw [mul_left_comm, mul_self_sqrt hL0.le]; ring
    have h5 : log (k p : ℝ) ≤ √(k p : ℝ) * log (k p) := by nlinarith
    have h6 : (3 * √(k p : ℝ) + 1) * (log (k p) + 4*x) =
        3 * (√(k p : ℝ) * log (k p)) + 12 * (√(k p : ℝ) * x) + log (k p) + 4*x := by ring
    rw [h6, hxs] at h1
    linarith
  have hcap : listCap p (k p) = exp (log (k p) + 4*x) := by
    unfold listCap; rw [exp_add, exp_log hk0]
  calc (m.choose (enumerationSize (k p)) : ℝ) ≤ (m:ℝ)^(enumerationSize (k p)) := by
        exact_mod_cast Nat.choose_le_pow m (enumerationSize (k p))
    _ ≤ (listCap p (k p))^(enumerationSize (k p)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
    _ = exp (enumerationSize (k p) * (log (k p) + 4*x)) := by rw [hcap, ← exp_nat_mul]
    _ ≤ exp (log p * 12.5) := exp_le_exp.mpr hexp
    _ = _ := by rw [← rpow_def_of_pos hpR]

/-- Theorem 3(a), runtime: for all large `p` and every input, the program returns an output of the
enumeration algorithm with at most `400 n p^14` operations. -/
theorem enumeration_runtime {k : ℕ → ℕ} (h : SmallRegime k) : ∀ᶠ p in atTop, ∀ n : ℕ, 1 ≤ n →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n), IsEnumerationOutput (k p) X y (enumerationC (k p) X y).val ∧
      ((enumerationC (k p) X y).cost : ℝ) ≤ 400 * (n * (p:ℝ)^14) := by
  filter_upwards [branch_count h, eventually_ge_atTop 2, h.small.eventually (gt_mem_nhds one_pos),
    h.top.eventually_ge_atTop 1] with p hb hp hkp hk1 n hn X y
  refine ⟨enumerationC_val (k p) X y, ?_⟩
  have hp1 : 1 ≤ p := by omega
  have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp1
  have hpR0 : (0:ℝ) < p := by linarith
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_one hpR0] at hkp
  have hc := enumerationC_cost hn hp1 (k := k p) X y (M := ⌊(p:ℝ)^(12.5:ℝ)⌋₊) fun hm =>
    Nat.le_floor (hb _ hm)
  have hcR : ((enumerationC (k p) X y).cost : ℝ) ≤ 40*(n*p) + enumerationSize (k p) +
      (⌊(p:ℝ)^(12.5:ℝ)⌋₊ : ℝ) * ((25 + 9*cleanupSteps p)*(n*p)) := by exact_mod_cast hc
  have hs0 : (enumerationSize (k p) : ℝ) ≤ 4 * (n*p) := by
    have h1 : (enumerationSize (k p) : ℝ) ≤ 3 * √(k p : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : √(k p : ℝ) ≤ k p := by
      have : (1:ℝ) ≤ k p := by exact_mod_cast hk1
      rw [sqrt_le_left (by linarith)]; nlinarith
    nlinarith
  have hfl : (⌊(p:ℝ)^(12.5:ℝ)⌋₊ : ℝ) ≤ (p:ℝ)^(12.5:ℝ) := Nat.floor_le (by positivity)
  have hS : 25 + 9*(cleanupSteps p : ℝ) ≤ 169 * (p:ℝ)^(0.5:ℝ) := by
    have h1 := cleanupSteps_le hp
    have h2 : log (p:ℝ) ≤ 2 * (p:ℝ)^(0.5:ℝ) := by
      have h3 := log_le_sub_one_of_pos (rpow_pos_of_pos hpR0 0.5)
      rw [log_rpow hpR0] at h3; linarith
    have h3 : 1 ≤ (p:ℝ)^(0.5:ℝ) := one_le_rpow hpR (by norm_num)
    linarith
  have hnp0 : (0:ℝ) ≤ n*p := by positivity
  have hpow : (p:ℝ)^(12.5:ℝ) * (p:ℝ)^(0.5:ℝ) * p = (p:ℝ)^14 := by
    rw [← rpow_add hpR0, show (12.5:ℝ) + 0.5 = ((13:ℕ):ℝ) by norm_num, rpow_natCast]; ring
  have hp14 : (p:ℝ) ≤ (p:ℝ)^14 := le_self_pow₀ hpR (by norm_num)
  have h5 : (⌊(p:ℝ)^(12.5:ℝ)⌋₊ : ℝ) * ((25 + 9*cleanupSteps p)*(n*p)) ≤ 169 * (n*(p:ℝ)^14) := by
    calc _ ≤ (p:ℝ)^(12.5:ℝ) * ((169 * (p:ℝ)^(0.5:ℝ))*(n*p)) :=
          mul_le_mul hfl (mul_le_mul_of_nonneg_right hS hnp0) (by positivity) (by positivity)
      _ = 169 * (n * ((p:ℝ)^(12.5:ℝ) * (p:ℝ)^(0.5:ℝ) * p)) := by ring
      _ = _ := by rw [hpow]
  have h6 : (n:ℝ)*p ≤ n*(p:ℝ)^14 := mul_le_mul_of_nonneg_left hp14 (by linarith)
  have h7 : (0:ℝ) ≤ n*(p:ℝ)^14 := by positivity
  linarith

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
