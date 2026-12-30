import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsCoupling
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.StoppedMartingale

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Lemma 7 (`lem:causality`): World-0 Local Causality and Coupling Transfer to World 1 -/

/-- Threshold `θ₀ = 0.01` and corresponding minority probability `η₀ = 0.00086`. -/
noncomputable def theta0 : ℝ := 0.01
noncomputable def eta0 : ℝ := 0.00085

/-- Numeric verification: `binaryEntropy 0.00085 ≤ 0.01 = theta0`, so `binaryEntropy q > theta0`
implies `min q (1 - q) > eta0`. -/
theorem binaryEntropy_eta0_le : binaryEntropy eta0 ≤ theta0 := by
  unfold binaryEntropy negPLogP eta0 theta0
  simp only [show ¬ ((0.00085 : ℝ) ≤ 0) by norm_num, show ¬ (1 - (0.00085 : ℝ) ≤ 0) by norm_num, ↓reduceIte]
  have hlog2_gt : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have h1 : Real.log (1 / (0.00085 : ℝ)) ≤ 10 * Real.log 2 + 153 / 1024 := by
    have hlt : (1 / (0.00085 : ℝ)) ≤ (2 : ℝ) ^ (10 : ℕ) * ((1177 : ℝ) / 1024) := by norm_num
    calc Real.log (1 / (0.00085 : ℝ))
        ≤ Real.log ((2 : ℝ) ^ (10 : ℕ) * ((1177 : ℝ) / 1024)) := Real.log_le_log (by norm_num) hlt
      _ = 10 * Real.log 2 + Real.log ((1177 : ℝ) / 1024) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 10 * Real.log 2 + ((1177 : ℝ) / 1024 - 1) := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1177 / 1024 by norm_num)]
      _ = 10 * Real.log 2 + 153 / 1024 := by norm_num
  have h2 : (1 - (0.00085 : ℝ)) * Real.log (1 / (1 - (0.00085 : ℝ))) ≤ 0.00085 := by
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - 0.00085) by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 1 - 0.00085 by norm_num)
    refine hmul.trans (le_of_eq ?_); norm_num
  have hrew : -(0.00085 : ℝ) * log2 0.00085 + -(1 - 0.00085) * log2 (1 - 0.00085) =
      ((0.00085 : ℝ) * Real.log (1 / 0.00085) + (1 - 0.00085) * Real.log (1 / (1 - 0.00085))) / Real.log 2 := by
    unfold log2
    rw [one_div, one_div, Real.log_inv, Real.log_inv]
    ring
  rw [hrew, div_le_iff₀ hlog2_pos]
  have hlog2_lt : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
  nlinarith

/-- If `q ∈ [0, 1]` and `theta0 < binaryEntropy q`, then `eta0 < min q (1 - q)`. -/
theorem eta0_lt_min_of_theta0_lt_binaryEntropy {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hgt : theta0 < binaryEntropy q) : eta0 < min q (1 - q) := by
  by_contra hle; push Not at hle
  set m := min q (1 - q)
  have hm0 : 0 ≤ m := le_min hq0 (by linarith)
  have hm_half : m ≤ 1 / 2 := by
    rcases le_total q (1 - q) with h | h
    · dsimp [m]; rw [min_eq_left h]; linarith
    · dsimp [m]; rw [min_eq_right h]; linarith
  have hbin_eq : binaryEntropy m = binaryEntropy q := by
    rcases le_total q (1 - q) with h | h
    · dsimp [m]; rw [min_eq_left h]
    · dsimp [m]; rw [min_eq_right h, binaryEntropy_symm]
  have hmono := binaryEntropy_strictMonoOn.monotoneOn ⟨hm0, hm_half⟩ ⟨by unfold eta0; norm_num, by unfold eta0; norm_num⟩ hle
  linarith [binaryEntropy_eta0_le]

/-! #### General `m`-bit Coupling Transfer Inequality -/

/-- **General `m`-bit coupling transfer lemma:**
For any `U : ω → (Fin m → Bool)` and two side-information views `W0, W1 : ω → β` that agree
on an event `D` with `P(¬ D) = ζ`:
`H(U | W0) - H(U | W1) ≤ binaryEntropy ζ + ζ * m` (and symmetrically `H(U | W1) - H(U | W0) ≤ binaryEntropy ζ + ζ * m`). -/
theorem condEntropy_transfer_bits {ω β : Type*} [Fintype ω] [Fintype β] {m : ℕ}
    (P : ProbDist ω) (U : ω → (Fin m → Bool)) (W0 W1 : ω → β) (D : ω → Prop)
    (hagree : ∀ x, D x → W1 x = W0 x) :
    let ζ := distExpect P (fun x => if D x then (0 : ℝ) else 1)
    condEntropy (P.map fun x => (U x, W0 x)) - condEntropy (P.map fun x => (U x, W1 x)) ≤
      binaryEntropy ζ + ζ * (m : ℝ) := by
  intro ζ
  let F : ω → Bool := fun x => decide (¬ D x)
  have hζ_eq : (P.map F).pmf true = ζ := by
    simp only [ProbDist.map, ζ, distExpect, F]
    apply Finset.sum_congr rfl; intro x _; by_cases h : D x <;> simp [h]
  -- Step 1: `H(U | W0) ≤ H(U | W0, F) + H(F) = H(U | W0, F) + binaryEntropy ζ`.
  have hstep1 : condEntropy (P.map fun x => (U x, W0 x)) ≤
      condEntropy (P.map fun x => (U x, (F x, W0 x))) + binaryEntropy ζ := by
    have hch1 := condEntropy_pair (P.map fun x => (U x, (F x, W0 x)))
    have hch2 := condEntropy_pair (P.map fun x => (F x, (U x, W0 x)))
    have hsw := condEntropy_map_equiv_fst (P.map fun x => ((U x, F x), W0 x)) (Equiv.prodComm _ _)
    simp_rw [probDist_map_map] at hch1 hch2 hsw
    dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hch1 hch2 hsw
    have hnn := Bridge.condEntropy_nonneg (P.map fun x => (F x, (U x, W0 x)))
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
  -- Step 2: `H(U | F, W1) ≤ H(U | W1)` (conditioning reduces entropy).
  have hstep2 : condEntropy (P.map fun x => (U x, (F x, W1 x))) ≤
      condEntropy (P.map fun x => (U x, W1 x)) := by
    have h := condEntropy_map_snd_le (P.map fun x => (U x, (F x, W1 x))) Prod.snd
    rw [probDist_map_map] at h; exact h
  -- Step 3: `H(U | F, W0) - H(U | F, W1) ≤ ζ * m` (since on `F = false`, `W0 = W1`, so fiber entropies match!).
  have hstep3 : condEntropy (P.map fun x => (U x, (F x, W0 x))) -
      condEntropy (P.map fun x => (U x, (F x, W1 x))) ≤ ζ * (m : ℝ) := by
    rw [condEntropy_eq_expect, condEntropy_eq_expect]
    unfold distExpect
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    -- On `b = false` (`D` holds), `(F x, W0 x) = (false, w) ↔ (F x, W1 x) = (false, w)`!
    have hfalse_eq : ∑ w : β,
        (P.map fun x => (U x, (F x, W0 x))).snd.pmf (false, w) *
          shannonEntropy (condDist (P.map fun x => (U x, (F x, W0 x))) (false, w)) =
        ∑ w : β,
        (P.map fun x => (U x, (F x, W1 x))).snd.pmf (false, w) *
          shannonEntropy (condDist (P.map fun x => (U x, (F x, W1 x))) (false, w)) := by
      apply Finset.sum_congr rfl; intro w _
      have hpmf_eq : ∀ u : Fin m → Bool,
          (P.map fun x => (U x, (F x, W0 x))).pmf (u, (false, w)) =
          (P.map fun x => (U x, (F x, W1 x))).pmf (u, (false, w)) := by
        intro u; simp only [ProbDist.map]
        apply Finset.sum_congr rfl; intro x _
        by_cases hD : D x
        · have hF : F x = false := by simp [F, hD]
          by_cases h1 : (U x, (F x, W0 x)) = (u, (false, w))
          · have h2 : (U x, (F x, W1 x)) = (u, (false, w)) := by rwa [hagree x hD]
            rw [ite_eq_left h1, ite_eq_left h2]
          · have h2 : (U x, (F x, W1 x)) ≠ (u, (false, w)) := by rwa [hagree x hD]
            rw [ite_eq_right h1, ite_eq_right h2]
        · have hF : F x = true := by simp [F, hD]
          have h1 : (U x, (F x, W0 x)) ≠ (u, (false, w)) := fun h => by
            have := congrArg (fun p => p.2.1) h; rw [hF] at this; exact Bool.noConfusion this
          have h2 : (U x, (F x, W1 x)) ≠ (u, (false, w)) := fun h => by
            have := congrArg (fun p => p.2.1) h; rw [hF] at this; exact Bool.noConfusion this
          rw [ite_eq_right h1, ite_eq_right h2]
      have hsnd_eq : (P.map fun x => (U x, (F x, W0 x))).snd.pmf (false, w) =
          (P.map fun x => (U x, (F x, W1 x))).snd.pmf (false, w) := by
        simp only [ProbDist.snd]; exact Finset.sum_congr rfl fun u _ => hpmf_eq u
      have hcd_eq : condDist (P.map fun x => (U x, (F x, W0 x))) (false, w) =
          condDist (P.map fun x => (U x, (F x, W1 x))) (false, w) := by
        apply probDist_eq_of_pmf'; intro u
        by_cases hpos : 0 < (P.map fun x => (U x, (F x, W0 x))).snd.pmf (false, w)
        · have hpos1 : 0 < (P.map fun x => (U x, (F x, W1 x))).snd.pmf (false, w) := by rwa [← hsnd_eq]
          rw [condDist_pmf _ hpos, condDist_pmf _ hpos1, hpmf_eq, hsnd_eq]
        · have hpos1 : ¬ 0 < (P.map fun x => (U x, (F x, W1 x))).snd.pmf (false, w) := by rwa [← hsnd_eq]
          simp only [condDist, hpos, hpos1, ↓reduceDIte]
      rw [hcd_eq, hsnd_eq]
    have htrue_le : ∑ w : β,
        (P.map fun x => (U x, (F x, W0 x))).snd.pmf (true, w) *
          shannonEntropy (condDist (P.map fun x => (U x, (F x, W0 x))) (true, w)) ≤
        ζ * (m : ℝ) := by
      calc ∑ w : β, _ ≤ ∑ w : β, (P.map fun x => (U x, (F x, W0 x))).snd.pmf (true, w) * (m : ℝ) := by
            apply Finset.sum_le_sum; intro w _
            apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
            simpa [Fintype.card_fin] using shannonEntropy_le_card_bits (condDist (P.map fun x => (U x, (F x, W0 x))) (true, w))
        _ = (∑ w : β, (P.map fun x => (U x, (F x, W0 x))).snd.pmf (true, w)) * (m : ℝ) := by rw [← Finset.sum_mul]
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
        (P.map fun x => (U x, (F x, W1 x))).snd.pmf (true, w) *
          shannonEntropy (condDist (P.map fun x => (U x, (F x, W1 x))) (true, w)) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (ProbDist.nonneg _ _) (Bridge.shannonEntropy_nonneg _)
    linarith
  linarith

/-- Binary (`Bool`) specialization of `condEntropy_transfer_bits`:
`|H(U | W0) - H(U | W1)| ≤ binaryEntropy ζ + ζ`. -/
theorem condEntropy_transfer_bool {ω β : Type*} [Fintype ω] [Fintype β]
    (P : ProbDist ω) (U : ω → Bool) (W0 W1 : ω → β) (D : ω → Prop)
    (hagree : ∀ x, D x → W1 x = W0 x) :
    let ζ := distExpect P (fun x => if D x then (0 : ℝ) else 1)
    condEntropy (P.map fun x => (U x, W0 x)) - condEntropy (P.map fun x => (U x, W1 x)) ≤
      binaryEntropy ζ + ζ := by
  intro ζ
  let eqv : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b, invFun := fun f => f 0, left_inv := fun _ => rfl, right_inv := fun f => funext fun i => by fin_cases i; rfl }
  have h0 := condEntropy_map_equiv_fst (P.map fun x => (U x, W0 x)) eqv
  have h1 := condEntropy_map_equiv_fst (P.map fun x => (U x, W1 x)) eqv
  rw [probDist_map_map] at h0 h1
  have h := condEntropy_transfer_bits (m := 1) P (fun x _ => U x) W0 W1 D hagree
  dsimp only [Function.comp_def, eqv, Equiv.coe_fn_mk] at h0 h1
  simp only [Nat.cast_one, mul_one] at h
  linarith

/-! #### Cut Index `m₀`, Slot-Level Telescoping, and Lemma 7 -/

/-- First slot `t ≤ N` at which `bitCondEntropy s k t ≤ theta0` (or `N + 1` if never). -/
noncomputable def hitLowSlot {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (xy : TreeInput T 0 × TreeInput T 1) : ℕ :=
  let S := (Finset.range (N + 1)).filter fun t =>
    bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy) ≤ theta0
  if h : S.Nonempty then S.min' h else N + 1

theorem lt_hitLowSlot_iff {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (xy : TreeInput T 0 × TreeInput T 1) {t : ℕ} (ht : t ≤ N) :
    t < hitLowSlot s k xy ↔
      ∀ u ≤ t, theta0 < bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) := by
  unfold hitLowSlot
  set S := (Finset.range (N + 1)).filter fun u =>
    bitCondEntropy s k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s u xy) ≤ theta0
  by_cases hne : S.Nonempty
  · rw [dif_pos hne]
    constructor
    · intro hlt u hu
      by_contra hle; push Not at hle
      have hmem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have hmin := Finset.min'_le S u hmem
      omega
    · intro hall
      have hmem := Finset.min'_mem S hne
      have hle := (Finset.mem_filter.mp hmem).2
      by_contra hge; push Not at hge
      linarith [hall (S.min' hne) hge]
  · rw [dif_neg hne]
    constructor
    · intro _ u hu
      by_contra hle; push Not at hle
      exact hne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩⟩
    · intro _; omega

/-- Cut index `m₀(e, tStar, xy)`: smallest Bob-owned level `k < T` (`k % 2 = 1`) with
`hitLowSlot (strat.noiseless e) k xy > tStar.val`, or `T + 1` if none exists. -/
noncomputable def cutIdx {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (xy : TreeInput T 0 × TreeInput T 1) : ℕ :=
  let S := (Finset.univ : Finset (Fin T)).filter fun k =>
    k.val % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless e) k xy
  if h : S.Nonempty then (S.min' h).val else T + 1

/-- Alice's path prefix strictly before `cutIdx`: `P_{odd, < m₀}`, represented as a
`StoppedPrefix (T / 2)` of Alice's `T / 2` path bits `(B_0, B_2, ..., B_{T-2})`. -/
def alicePathBits {T : ℕ} (hTev : Even T) (xy : TreeInput T 0 × TreeInput T 1) : Fin (T / 2) → Bool :=
  fun i => (treeProtocol T).transcript xy.1 xy.2 ⟨2 * i.val, by obtain ⟨k, rfl⟩ := hTev; have := i.isLt; omega⟩

noncomputable def cutStopLen {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (xy : TreeInput T 0 × TreeInput T 1) : Fin (T / 2 + 1) :=
  ⟨min ((cutIdx strat e tStar xy + 1) / 2) (T / 2), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- `transcriptBefore (strat.noiseless e) t xy` depends only on `e` strictly before `t`. -/
theorem transcriptBefore_eq_of_mask_eq_lt {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e1 e2 : Fin N → Bool) (t : ℕ) (ht : t ≤ N)
    (hmask : ∀ u : Fin N, u.val < t → e1 u = e2 u) (xy : TreeInput T 0 × TreeInput T 1) :
    ∀ (u : Fin N) (hu : u.val < t) (h1 : e1 u = false) (h2 : e2 u = false),
      transcriptBefore (strat.noiseless e1) t xy ⟨⟨u, h1⟩, hu⟩ =
      transcriptBefore (strat.noiseless e2) t xy ⟨⟨u, h2⟩, hu⟩ := by
  suffices hall : ∀ (k : ℕ) (u : Fin N) (hu : u.val < t) (h1 : e1 u = false) (h2 : e2 u = false),
      u.val = k →
      (strat.noiseless e1).transcript xy.1 xy.2 ⟨u, h1⟩ =
      (strat.noiseless e2).transcript xy.1 xy.2 ⟨u, h2⟩ by
    intro u hu h1 h2; exact hall u.val u hu h1 h2 rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu h1 h2 huk
    rw [(strat.noiseless e1).transcript_follows xy.1 xy.2 ⟨u, h1⟩,
        (strat.noiseless e2).transcript_follows xy.1 xy.2 ⟨u, h2⟩]
    change (if strat.schedule u = true then
      strat.bob u xy.2 (heard strat.schedule true u.isLt.le
        (fun i => if h : e1 (Fin.castLE u.isLt.le i) = false then
          some ((strat.noiseless e1).transcript xy.1 xy.2 ⟨Fin.castLE u.isLt.le i, h⟩) else none))
      else strat.alice u xy.1 (heard strat.schedule false u.isLt.le
        (fun i => if h : e1 (Fin.castLE u.isLt.le i) = false then
          some ((strat.noiseless e1).transcript xy.1 xy.2 ⟨Fin.castLE u.isLt.le i, h⟩) else none))) =
      (if strat.schedule u = true then
      strat.bob u xy.2 (heard strat.schedule true u.isLt.le
        (fun i => if h : e2 (Fin.castLE u.isLt.le i) = false then
          some ((strat.noiseless e2).transcript xy.1 xy.2 ⟨Fin.castLE u.isLt.le i, h⟩) else none))
      else strat.alice u xy.1 (heard strat.schedule false u.isLt.le
        (fun i => if h : e2 (Fin.castLE u.isLt.le i) = false then
          some ((strat.noiseless e2).transcript xy.1 xy.2 ⟨Fin.castLE u.isLt.le i, h⟩) else none)))
    have hins : (fun i : Fin u.val => if h : e1 (Fin.castLE u.isLt.le i) = false then
          some ((strat.noiseless e1).transcript xy.1 xy.2 ⟨Fin.castLE u.isLt.le i, h⟩) else none) =
        (fun i : Fin u.val => if h : e2 (Fin.castLE u.isLt.le i) = false then
          some ((strat.noiseless e2).transcript xy.1 xy.2 ⟨Fin.castLE u.isLt.le i, h⟩) else none) := by
      funext i
      have hi_lt : (Fin.castLE u.isLt.le i).val < t := lt_trans i.isLt hu
      have hmi : e1 (Fin.castLE u.isLt.le i) = e2 (Fin.castLE u.isLt.le i) := hmask _ hi_lt
      by_cases he : e1 (Fin.castLE u.isLt.le i) = false
      · have he2 : e2 (Fin.castLE u.isLt.le i) = false := hmi ▸ he
        simp only [he, he2, ↓reduceDIte]
        exact congrArg some (ih i.val (huk ▸ i.isLt) (Fin.castLE u.isLt.le i) hi_lt he he2 rfl)
      · have he2 : ¬ e2 (Fin.castLE u.isLt.le i) = false := hmi ▸ he
        simp [he, he2]
    rw [hins]

/-- If `e1` and `e2` agree on all slots `< t`, then `bitCondEntropy` at any `u ≤ t` is identical! -/
theorem bitCondEntropy_eq_of_mask_eq_lt {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e1 e2 : Fin N → Bool) (t : ℕ) (ht : t ≤ N)
    (hmask : ∀ u : Fin N, u.val < t → e1 u = e2 u)
    (k : Fin T) (u : ℕ) (hu : u ≤ t) (xy : TreeInput T 0 × TreeInput T 1) :
    bitCondEntropy (strat.noiseless e1) k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
      (transcriptBefore (strat.noiseless e1) u xy) =
    bitCondEntropy (strat.noiseless e2) k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
      (transcriptBefore (strat.noiseless e2) u xy) := by
  have hmask_u : ∀ w : Fin N, w.val < u → e1 w = e2 w := fun w hw => hmask w (lt_of_lt_of_le hw hu)
  let eqvD : DeliveredBefore e1 u ≃ DeliveredBefore e2 u :=
    { toFun := fun d => ⟨⟨d.1.1, by rw [← hmask_u d.1.1 d.2]; exact d.1.2⟩, d.2⟩
      invFun := fun d => ⟨⟨d.1.1, by rw [hmask_u d.1.1 d.2]; exact d.1.2⟩, d.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htr_eq : ∀ xy' : TreeInput T 0 × TreeInput T 1,
      transcriptBefore (strat.noiseless e1) u xy' ∘ eqvD.symm = transcriptBefore (strat.noiseless e2) u xy' := by
    intro xy'; funext d
    exact transcriptBefore_eq_of_mask_eq_lt strat e1 e2 u (hu.trans ht) hmask_u xy' d.1.1 d.2 _ d.1.2
  have htr_iff : ∀ xy' : TreeInput T 0 × TreeInput T 1,
      transcriptBefore (strat.noiseless e1) u xy' = transcriptBefore (strat.noiseless e1) u xy ↔
      transcriptBefore (strat.noiseless e2) u xy' = transcriptBefore (strat.noiseless e2) u xy := by
    intro xy'; constructor
    · intro h; rw [← htr_eq xy', ← htr_eq xy, h]
    · intro h; funext d
      have h1 := congrFun (htr_eq xy') (eqvD d)
      have h2 := congrFun (htr_eq xy) (eqvD d)
      have h3 := congrFun h (eqvD d)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1 h2
      rw [h1, h3, ← h2]
  rw [bitCondEntropy_eq_binaryEntropy, bitCondEntropy_eq_binaryEntropy]
  congr 1
  unfold bitCondProb
  have hsnd : (((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e1) u xy'))).snd.pmf
      (((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e1) u xy))) =
      (((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e2) u xy'))).snd.pmf
      (((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e2) u xy))) := by
    rw [probDist_map_snd, probDist_map_snd]
    simp only [ProbDist.map]
    apply Finset.sum_congr rfl; intro xy' _
    by_cases h1 : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le
    · simp only [Prod.mk.injEq, h1, true_and, htr_iff xy']
    · simp [h1]
  have hnum : (((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e1) u xy'))).pmf
      (true, ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e1) u xy))) =
      (((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e2) u xy'))).pmf
      (true, ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e2) u xy))) := by
    simp only [ProbDist.map]
    apply Finset.sum_congr rfl; intro xy' _
    by_cases h1 : (treeProtocol T).transcript xy'.1 xy'.2 k = true ∧
        (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le
    · simp only [Prod.mk.injEq, h1.1, h1.2, true_and, htr_iff xy']
    · have ha : ¬ ((treeProtocol T).transcript xy'.1 xy'.2 k = true ∧
          (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le ∧
          transcriptBefore (strat.noiseless e1) u xy' = transcriptBefore (strat.noiseless e1) u xy) :=
        fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
      have hb : ¬ ((treeProtocol T).transcript xy'.1 xy'.2 k = true ∧
          (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le ∧
          transcriptBefore (strat.noiseless e2) u xy' = transcriptBefore (strat.noiseless e2) u xy) :=
        fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
      simp [ha, hb]
  by_cases hp : 0 < (((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e1) u xy'))).snd.pmf
      (((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e1) u xy)))
  · have hp2 : 0 < (((treeLaw T).map fun xy' =>
        ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e2) u xy'))).snd.pmf
        (((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e2) u xy))) := by rwa [← hsnd]
    rw [condDist_pmf _ hp, condDist_pmf _ hp2, hnum, hsnd]
  · have hp2 : ¬ 0 < (((treeLaw T).map fun xy' =>
        ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e2) u xy'))).snd.pmf
        (((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore (strat.noiseless e2) u xy))) := by rwa [← hsnd]
    simp only [condDist, hp, hp2, ↓reduceIte]
    rfl

/-- **Cut index invariance between World 0 and World 1:**
Because `maskW0` and `maskW1` agree strictly before `tStar`, `cutIdx` is identically equal
in Worlds 0 and 1! -/
theorem cutIdx_world01_eq {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L r : ℕ) (e : Fin N → Bool) (tStar : Fin N) (xy : TreeInput T 0 × TreeInput T 1) :
    cutIdx strat (maskW1 off L r e tStar) tStar xy =
    cutIdx strat (maskW0 off L r e) tStar xy := by
  have hmask : ∀ u : Fin N, u.val < tStar.val → maskW1 off L r e tStar u = maskW0 off L r e u := by
    intro u hu
    have hne : u ≠ tStar := fun h => by subst h; exact lt_irrefl _ hu
    simp [maskW0, maskW1, hne]
  have hhit_iff : ∀ k : Fin T,
      tStar.val < hitLowSlot (strat.noiseless (maskW1 off L r e tStar)) k xy ↔
      tStar.val < hitLowSlot (strat.noiseless (maskW0 off L r e)) k xy := by
    intro k
    rw [lt_hitLowSlot_iff _ k xy tStar.isLt.le, lt_hitLowSlot_iff _ k xy tStar.isLt.le]
    apply forall_congr'; intro u; apply imp_congr_right; intro hu
    rw [bitCondEntropy_eq_of_mask_eq_lt strat (maskW1 off L r e tStar) (maskW0 off L r e)
      tStar.val tStar.isLt.le hmask k u hu xy]
  unfold cutIdx
  have hS_eq : (Finset.univ.filter fun k : Fin T =>
      k.val % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless (maskW1 off L r e tStar)) k xy) =
      (Finset.univ.filter fun k : Fin T =>
      k.val % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless (maskW0 off L r e)) k xy) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff k]
  simp only [hS_eq]

/-- **Measurability of `cutIdx`:** for any fixed erasure mask `e`, Alice slot `tStar`,
and Bob-owned level `m < T` (`m % 2 = 1`), the event `{cutIdx strat e tStar xy = m}`
depends ONLY on `((treeProtocol T).prefix xy.1 xy.2 m _, transcriptBefore (strat.noiseless e) tStar.val xy)`.
(And likewise for `m = T + 1`, depending on `(P, transcriptBefore ... tStar.val xy)`.) -/
theorem cutIdx_eq_of_prefix_transcript_eq {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (m : ℕ) (hm : m ≤ T)
    (xy1 xy2 : TreeInput T 0 × TreeInput T 1)
    (hpref : (treeProtocol T).prefix xy1.1 xy1.2 m hm = (treeProtocol T).prefix xy2.1 xy2.2 m hm)
    (htr : transcriptBefore (strat.noiseless e) tStar.val xy1 =
           transcriptBefore (strat.noiseless e) tStar.val xy2) :
    (cutIdx strat e tStar xy1 = m ↔ cutIdx strat e tStar xy2 = m) := by
  -- For every `u ≤ tStar.val`, `transcriptBefore s u xy1 = transcriptBefore s u xy2`!
  have htr_u : ∀ u ≤ tStar.val,
      transcriptBefore (strat.noiseless e) u xy1 = transcriptBefore (strat.noiseless e) u xy2 := by
    intro u hu; funext d
    exact congrFun htr ⟨d.1, lt_of_lt_of_le d.2 hu⟩
  -- For every `k < m`, `prefix k` agrees for `xy1` and `xy2`, hence `tStar < hitLowSlot k` agrees!
  have hhit_lt : ∀ k : Fin T, k.val ≤ m →
      (tStar.val < hitLowSlot (strat.noiseless e) k xy1 ↔
       tStar.val < hitLowSlot (strat.noiseless e) k xy2) := by
    intro k hk
    have hpk : (treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le =
               (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le := by
      funext i
      rw [← (treeProtocol T).prefix_castLE xy1.1 xy1.2 hk hm i,
          ← (treeProtocol T).prefix_castLE xy2.1 xy2.2 hk hm i]
      exact congrFun hpref (Fin.castLE hk i)
    rw [lt_hitLowSlot_iff _ k xy1 tStar.isLt.le, lt_hitLowSlot_iff _ k xy2 tStar.isLt.le]
    apply forall_congr'; intro u; apply imp_congr_right; intro hu
    rw [hpk, htr_u u hu]
  -- Now `{cutIdx = m}` (for `m < T`) means: `m % 2 = 1 ∧ tStar < hitLowSlot m ∧ ∀ k < m, k % 2 = 1 → ¬(tStar < hitLowSlot k)`.
  have hiff : ∀ xy : TreeInput T 0 × TreeInput T 1,
      cutIdx strat e tStar xy = m ↔
      ∃ hmT : m < T, m % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless e) ⟨m, hmT⟩ xy ∧
        ∀ k : Fin T, k.val < m → k.val % 2 = 1 → ¬ (tStar.val < hitLowSlot (strat.noiseless e) k xy) := by
    intro xy; unfold cutIdx
    set S := (Finset.univ : Finset (Fin T)).filter fun k =>
      k.val % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless e) k xy
    constructor
    · intro h
      by_cases hne : S.Nonempty
      · rw [dif_pos hne] at h
        have hmem := Finset.min'_mem S hne
        have hlt : m < T := h ▸ (S.min' hne).isLt
        have hmin_eq : S.min' hne = ⟨m, hlt⟩ := Fin.ext h
        rw [hmin_eq] at hmem
        have ⟨hodd, hgt⟩ := (Finset.mem_filter.mp hmem).2
        refine ⟨hlt, hodd, hgt, fun k hk hko hkg => ?_⟩
        have hkm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hko, hkg⟩
        have hle := Finset.min'_le S k hkm
        rw [hmin_eq] at hle; exact not_lt_of_ge hle hk
      · rw [dif_neg hne] at h; omega
    · rintro ⟨hmT, hodd, hgt, hnone⟩
      have hmem : (⟨m, hmT⟩ : Fin T) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd, hgt⟩
      have hne : S.Nonempty := ⟨⟨m, hmT⟩, hmem⟩
      rw [dif_pos hne]
      have hle : (S.min' hne).val ≤ m := Finset.min'_le S ⟨m, hmT⟩ hmem
      have hge : m ≤ (S.min' hne).val := by
        by_contra hlt; push Not at hlt
        have ⟨hko, hkg⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
        exact hnone (S.min' hne) hlt hko hkg
      omega
  rw [hiff xy1, hiff xy2]
  apply exists_congr; intro hmT
  apply and_congr_right; intro _
  rw [hhit_lt ⟨m, hmT⟩ le_rfl]
  apply and_congr_right; intro _
  apply forall_congr'; intro k; apply imp_congr_right; intro hk
  apply imp_congr_right; intro _
  rw [hhit_lt k hk.le]

set_option maxHeartbeats 600000 in
/-- **Alice-side slot-level off-path waste bound (Step 2b of Lemma 7):**
For ANY fixed erasure pattern `e`, letting `s := strat.noiseless e`, the sum over all
delivered Alice slots `tStar` of the conditional mutual information between Alice's future
path bits `P_{odd, > m₀}` and `U_{tStar}` (given `(m₀, V_{m₀ - 1}, B_{m₀}, Y, Π_{<tStar})`)
is bounded by `((1 - eta0) / eta0) * offPathWasteA s`! -/
theorem alice_future_mi_le_offPathWasteA {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) :
    -- For each Bob-owned `m` (`m.val % 2 = 1`), let `σ_m(xy)` be `min (hitLowSlot s m xy) N`.
    -- Then `∑_{m odd} E[subtreeDeficitX s m B_m (σ_m)] ≤ ((1 - eta0) / eta0) * offPathWasteA s`!
    ∑ m : {m : Fin T // m.val % 2 = 1},
      distExpect (treeLaw T) (fun xy =>
        subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1)
          (min (hitLowSlot s m.1 xy) N)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (min (hitLowSlot s m.1 xy) N) xy)) ≤
    ((1 - eta0) / eta0) * offPathWasteA s := by
  unfold offPathWasteA
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro m _
  have hη0_pos : 0 < eta0 := by unfold eta0; norm_num
  have hη0_lt1 : eta0 < 1 := by unfold eta0; norm_num
  -- Equivalent to `(eta0 / (1 - eta0)) * LHS ≤ RHS`.
  rw [← mul_le_mul_iff_right₀ (show 0 < eta0 / (1 - eta0) by positivity)]
  have hcancel : (eta0 / (1 - eta0)) * (((1 - eta0) / eta0) * distExpect (treeLaw T) (fun xy =>
      subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy))) =
      distExpect (treeLaw T) (fun xy =>
        subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy)) := by
    field_simp [hη0_pos.ne', (sub_pos.mpr hη0_lt1).ne']
  rw [hcancel]
  -- Telescope both LHS and RHS over single slots `t = 0, ..., N - 1`!
  have htel_RHS : distExpect (treeLaw T) (fun xy =>
      subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy)) =
      ∑ t ∈ Finset.range N, distExpect (treeLaw T) (fun xy =>
        subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (t + 1)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
        subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)) := by
    rw [← distExpect_finset_sum]; congr 1; funext xy
    have hsum := Finset.sum_range_sub (fun t =>
      subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)) N
    have h0 := subtreeDeficitX_zero s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy
    linarith
  have htel_LHS : distExpect (treeLaw T) (fun xy =>
      subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1)
        (min (hitLowSlot s m.1 xy) N)
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
        (transcriptBefore s (min (hitLowSlot s m.1 xy) N) xy)) =
      ∑ t ∈ Finset.range N, distExpect (treeLaw T) (fun xy =>
        if t < hitLowSlot s m.1 xy then
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)
        else 0) := by
    rw [← distExpect_finset_sum]; congr 1; funext xy
    set K := min (hitLowSlot s m.1 xy) N
    have hK_le : K ≤ N := min_le_right _ _
    have hK_eq : ∑ t ∈ Finset.range N, (if t < hitLowSlot s m.1 xy then
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)
        else 0) =
        ∑ t ∈ Finset.range K, (
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)) := by
      rw [← Finset.sum_range_add_sum_Ico _ hK_le]
      have h1 : ∑ t ∈ Finset.range K, (if t < hitLowSlot s m.1 xy then
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)
          else 0) =
          ∑ t ∈ Finset.range K, (
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)) := by
        apply Finset.sum_congr rfl; intro t ht
        have hlt : t < hitLowSlot s m.1 xy := lt_of_lt_of_le (Finset.mem_range.mp ht) (min_le_left _ _)
        simp [hlt]
      have h2 : ∑ t ∈ Finset.Ico K N, (if t < hitLowSlot s m.1 xy then
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        have hge : hitLowSlot s m.1 xy ≤ t := by
          have := (Finset.mem_Ico.mp ht).1; have := (Finset.mem_Ico.mp ht).2; dsimp [K] at *; omega
        simp [not_lt.mpr hge]
      rw [h1, h2, add_zero]
    rw [hK_eq]
    have hsum := Finset.sum_range_sub (fun t =>
      subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)) K
    have h0 := subtreeDeficitX_zero s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) xy
    linarith
  rw [htel_LHS, htel_RHS, Finset.mul_sum]
  apply Finset.sum_le_sum; intro t ht
  have htN : t < N := Finset.mem_range.mp ht
  -- Check whether slot `t` is a delivered Alice slot or not!
  by_cases hdel : ∃ d : Delivered mask, d.1.val = t ∧ s.schedule d = false
  · -- Delivered Alice slot! Condition on `(V_{m-1}, Π_{<t})` and apply `subtreeDeficitX_step_ratio`!
    have halice : ∀ d : Delivered mask, t ≤ d.1.val → d.1.val < t + 1 → s.schedule d = false := by
      intro d h1 h2
      obtain ⟨d0, hd0_val, hd0_s⟩ := hdel
      have hdeq : d = d0 := Subtype.ext (Fin.ext (by omega))
      rwa [hdeq]
    let g := fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s t xy)
    -- Law of total expectation over `(v, π) = g xy`:
    have hlte : ∀ (F : TreeInput T 0 × TreeInput T 1 → ℝ),
        distExpect (treeLaw T) F =
        ∑ vp, ((treeLaw T).map g).pmf vp *
          distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) F := by
      intro F; unfold distExpect
      have hsum : ∀ xy, (treeLaw T).pmf xy * F xy =
          ∑ vp, if g xy = vp then (treeLaw T).pmf xy * F xy else 0 := fun xy => by
        rw [Finset.sum_eq_single (g xy)]
        · simp
        · intro vp _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun xy _ => hsum xy, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro vp _
      by_cases hp : ((treeLaw T).map g).pmf vp = 0
      · rw [hp, zero_mul]; apply Finset.sum_eq_zero; intro xy _
        by_cases hg : g xy = vp
        · have hxy0 : (treeLaw T).pmf xy = 0 := by
            have hle := Finset.single_le_sum
              (f := fun xy' => if g xy' = vp then (treeLaw T).pmf xy' else 0)
              (fun xy' _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl) (Finset.mem_univ xy)
            simp only [hg, ↓reduceIte] at hle
            have hmp : ((treeLaw T).map g).pmf vp = ∑ xy', if g xy' = vp then (treeLaw T).pmf xy' else 0 := by
              unfold ProbDist.map; apply Finset.sum_congr rfl; intro a _; split_ifs <;> rfl
            linarith [ProbDist.nonneg (treeLaw T) xy]
          rw [if_pos hg, hxy0, zero_mul]
        · rw [if_neg hg]
      · have hpos : 0 < ((treeLaw T).map g).pmf vp := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hp)
        have hsnd : ((treeLaw T).map fun xy => (xy, g xy)).snd.pmf vp = ((treeLaw T).map g).pmf vp := by
          rw [probDist_map_snd]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro xy _
        rw [condDist_pmf _ (hsnd ▸ hpos), hsnd]
        have hnum : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, vp) =
            if g xy = vp then (treeLaw T).pmf xy else 0 := by
          simp only [ProbDist.map]
          rw [Finset.sum_eq_single xy]
          · by_cases hg : g xy = vp <;> simp [hg]
          · intro xy' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hnum]; by_cases hg : g xy = vp
        · rw [ite_eq_left hg, ite_eq_left hg]; field_simp [hpos.ne']
        · rw [ite_eq_right hg, ite_eq_right hg, zero_div, zero_mul, mul_zero]
    rw [hlte, hlte, Finset.mul_sum]
    apply Finset.sum_le_sum; intro ⟨v, π⟩ _
    by_cases hp : ((treeLaw T).map g).pmf (v, π) = 0
    · simp [hp]
    · have hpos : 0 < ((treeLaw T).map g).pmf (v, π) := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hp)
      have hrat := subtreeDeficitX_step_ratio s m.1 m.2 (Nat.le_succ t) halice v π hpos
      -- On the fiber `g xy = (v, π)`, `t < hitLowSlot s m.1 xy` is CONSTANT (depends only on `(v, π)`)!
      -- And when `t < hitLowSlot s m.1 xy`, we have `theta0 < bitCondEntropy s m.1 t v π`, hence `eta0 < Q`!
      rw [← mul_assoc, mul_comm (eta0 / (1 - eta0)), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hpos.le
      set P := condDist ((treeLaw T).map fun xy => (xy, g xy)) (v, π)
      by_cases hact : ∃ xy0, g xy0 = (v, π) ∧ t < hitLowSlot s m.1 xy0
      · obtain ⟨xy0, hxy0_g, hxy0_lt⟩ := hact
        have hgt_th : theta0 < bitCondEntropy s m.1 t v π := by
          have := (lt_hitLowSlot_iff s m.1 xy0 htN.le).mp hxy0_lt t le_rfl
          have hv : (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hxy0_g
          have hπ : transcriptBefore s t xy0 = π := congrArg Prod.snd hxy0_g
          rwa [hv, hπ] at this
        have hq0 : 0 ≤ bitCondProb s m.1 t v π := ProbDist.nonneg _ _
        have hq1 : bitCondProb s m.1 t v π ≤ 1 := by
          have hsum := (condDist ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 m.1,
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s t xy))) (v, π)).sum_one
          rw [Fintype.sum_bool] at hsum
          unfold bitCondProb; linarith [ProbDist.nonneg (condDist ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2 m.1,
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s t xy))) (v, π)) false]
        rw [bitCondEntropy_eq_binaryEntropy] at hgt_th
        have hη_lt_Q : eta0 < min (bitCondProb s m.1 t v π) (1 - bitCondProb s m.1 t v π) :=
          eta0_lt_min_of_theta0_lt_binaryEntropy hq0 hq1 hgt_th
        set Q := min (bitCondProb s m.1 t v π) (1 - bitCondProb s m.1 t v π)
        have hQ_lt1 : Q < 1 := by
          have : Q ≤ 1 / 2 := by
            rcases le_total (bitCondProb s m.1 t v π) (1 - bitCondProb s m.1 t v π) with h | h
            · dsimp [Q]; rw [min_eq_left h]; linarith
            · dsimp [Q]; rw [min_eq_right h]; linarith
          linarith
        have hratio_le : eta0 / (1 - eta0) ≤ Q / (1 - Q) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have hle_on : distExpect P (fun xy =>
              if t < hitLowSlot s m.1 xy then
                subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
                  ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
                subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
                  ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)
              else 0) =
            distExpect P (fun xy =>
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
                v (transcriptBefore s (t + 1) xy) -
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t v π) := by
          unfold distExpect; apply Finset.sum_congr rfl; intro xy _
          by_cases hP0 : P.pmf xy = 0
          · simp [hP0]
          · have hxy_g : g xy = (v, π) := by
              by_contra hne; apply hP0
              have hsnd : ((treeLaw T).map fun xy' => (xy', g xy')).snd.pmf (v, π) = ((treeLaw T).map g).pmf (v, π) := by
                rw [probDist_map_snd]
              rw [condDist_pmf _ (hsnd ▸ hpos)]
              have hnum0 : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, (v, π)) = 0 := by
                simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy' _
                by_cases he : xy' = xy
                · subst he; simp [hne]
                · simp [he]
              simp [hnum0]
            have hlt_xy : t < hitLowSlot s m.1 xy := by
              rw [lt_hitLowSlot_iff s m.1 xy htN.le]
              intro u hu
              have h1 := (lt_hitLowSlot_iff s m.1 xy0 htN.le).mp hxy0_lt u hu
              have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le =
                        (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le :=
                (congrArg Prod.fst hxy_g).trans (congrArg Prod.fst hxy0_g).symm
              have hπu : transcriptBefore s u xy = transcriptBefore s u xy0 := by
                funext d; exact congrFun ((congrArg Prod.snd hxy_g).trans (congrArg Prod.snd hxy0_g).symm) ⟨d.1, lt_of_lt_of_le d.2 hu⟩
              rwa [hv, hπu]
            have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hxy_g
            have hπ : transcriptBefore s t xy = π := congrArg Prod.snd hxy_g
            simp [hlt_xy, hv, hπ]
        have heq_off : distExpect P (fun xy =>
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (t + 1)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)) =
            distExpect P (fun xy =>
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (t + 1)
                v (transcriptBefore s (t + 1) xy) -
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t v π) := by
          unfold distExpect; apply Finset.sum_congr rfl; intro xy _
          by_cases hP0 : P.pmf xy = 0
          · simp [hP0]
          · have hxy_g : g xy = (v, π) := by
              by_contra hne; apply hP0
              have hsnd : ((treeLaw T).map fun xy' => (xy', g xy')).snd.pmf (v, π) = ((treeLaw T).map g).pmf (v, π) := by
                rw [probDist_map_snd]
              rw [condDist_pmf _ (hsnd ▸ hpos)]
              have hnum0 : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, (v, π)) = 0 := by
                simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy' _
                by_cases he : xy' = xy
                · subst he; simp [hne]
                · simp [he]
              simp [hnum0]
            have h1 : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hxy_g
            have h2 : transcriptBefore s t xy = π := congrArg Prod.snd hxy_g
            dsimp only
            rw [h1, h2]
        rw [hle_on, heq_off]
        exact (mul_le_mul_of_nonneg_right hratio_le hrat.1).trans hrat.2.2
      · -- No `xy0` on this fiber has `t < hitLowSlot`: LHS is 0, RHS ≥ 0!
        push Not at hact
        have hlhs0 : distExpect P (fun xy =>
            if t < hitLowSlot s m.1 xy then
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)
            else 0) = 0 := by
          unfold distExpect; apply Finset.sum_eq_zero; intro xy _
          by_cases hP0 : P.pmf xy = 0
          · simp [hP0]
          · have hxy_g : g xy = (v, π) := by
              by_contra hne; apply hP0
              have hsnd : ((treeLaw T).map fun xy' => (xy', g xy')).snd.pmf (v, π) = ((treeLaw T).map g).pmf (v, π) := by
                rw [probDist_map_snd]
              rw [condDist_pmf _ (hsnd ▸ hpos)]
              have hnum0 : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, (v, π)) = 0 := by
                simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy' _
                by_cases he : xy' = xy
                · subst he; simp [hne]
                · simp [he]
              simp [hnum0]
            simp [not_lt.mpr (hact xy hxy_g)]
        rw [hlhs0, mul_zero]
        -- RHS ≥ 0 by `hrat.2.1`!
        have heq_off : distExpect P (fun xy =>
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (t + 1)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)) =
            distExpect P (fun xy =>
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (t + 1)
                v (transcriptBefore s (t + 1) xy) -
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t v π) := by
          unfold distExpect; apply Finset.sum_congr rfl; intro xy _
          by_cases hP0 : P.pmf xy = 0
          · simp [hP0]
          · have hxy_g : g xy = (v, π) := by
              by_contra hne; apply hP0
              have hsnd : ((treeLaw T).map fun xy' => (xy', g xy')).snd.pmf (v, π) = ((treeLaw T).map g).pmf (v, π) := by
                rw [probDist_map_snd]
              rw [condDist_pmf _ (hsnd ▸ hpos)]
              have hnum0 : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, (v, π)) = 0 := by
                simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy' _
                by_cases he : xy' = xy
                · subst he; simp [hne]
                · simp [he]
              simp [hnum0]
            have h1 : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hxy_g
            have h2 : transcriptBefore s t xy = π := congrArg Prod.snd hxy_g
            dsimp only
            rw [h1, h2]
        rw [heq_off]; exact hrat.2.1
  · -- Not a delivered Alice slot: either erased or Bob slot! So `subtreeDeficitX` is INVARIANT at `t`!
    push Not at hdel
    have hbob : ∀ d : Delivered mask, t ≤ d.1.val → d.1.val < t + 1 → s.schedule d = true := by
      intro d h1 h2
      have hne : s.schedule d ≠ false := hdel d (by omega)
      exact Bool.eq_true_of_not_eq_false hne
    have hinv_on : ∀ xy, subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) =
        subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy) :=
      fun xy => subtreeDeficitX_invariant_bob_segment s m.1 _ (Nat.le_succ t) hbob xy
    have hinv_off : ∀ xy, subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (t + 1)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) =
        subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy) :=
      fun xy => subtreeDeficitX_invariant_bob_segment s m.1 _ (Nat.le_succ t) hbob xy
    simp_rw [hinv_on, hinv_off, sub_self, ite_self]
    simp [distExpect_const]

/-- Mutual information transfer for a binary variable `U` when `W1 = W0` on event `D`:
`I(A; U | W0) - 2 * (h_2(ζ) + ζ) ≤ I(A; U | W1)`. -/
theorem mi_transfer_bool {ω α β : Type*} [Fintype ω] [Fintype α] [Fintype β]
    (P : ProbDist ω) (U : ω → Bool) (A : ω → α) (W0 W1 : ω → β)
    (D : ω → Prop) (hagree : ∀ x, D x → W1 x = W0 x) :
    let ζ := distExpect P (fun x => if D x then (0 : ℝ) else 1)
    (condEntropy (P.map fun x => (U x, W0 x)) -
     condEntropy (P.map fun x => (U x, (A x, W0 x)))) -
    2 * (binaryEntropy ζ + ζ) ≤
    (condEntropy (P.map fun x => (U x, W1 x)) -
     condEntropy (P.map fun x => (U x, (A x, W1 x)))) := by
  intro ζ
  have ht1 := condEntropy_transfer_bool P U W0 W1 D hagree
  have ht2 := condEntropy_transfer_bool P U (fun x => (A x, W1 x)) (fun x => (A x, W0 x)) D
    (fun x hD => Prod.ext rfl (hagree x hD).symm)
  dsimp only [ζ] at *
  linarith only [ht1, ht2]

/-- Bob's World-0 missing-`U_{tStar}` view prior to `tBob`. -/
noncomputable def world0BobView {T N : ℕ} (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L r : ℕ) (tStar tBob : Fin N)
    (xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool)) :
    (TreeInput T 1 × ({t : Fin N // ¬ inBlock off L r t} → Bool)) × (Fin tBob.val → Option Bool) :=
  ((xye.1.2, fun t => xye.2 t.1),
   fun u => if u.val = tStar.val then none
            else heardBob strat (xye.1, maskW0 off L r xye.2) ⟨u.val, lt_trans u.isLt tBob.isLt⟩)

/-- Bob's World-1 actual view prior to `tBob`. -/
noncomputable def world1BobView {T N : ℕ} (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L r : ℕ) (tStar tBob : Fin N)
    (xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool)) :
    (TreeInput T 1 × ({t : Fin N // ¬ inBlock off L r t} → Bool)) × (Fin tBob.val → Option Bool) :=
  ((xye.1.2, fun t => xye.2 t.1),
   fun u => heardBob strat (xye.1, maskW1 off L r xye.2 tStar) ⟨u.val, lt_trans u.isLt tBob.isLt⟩)

/-- Agreement event `D_r`: Alice's heard symbols in block `r` are identical in Worlds 0 and 1. -/
def blockAgreeEvent {T N L K off : ℕ} (hK : off + 2 * L * K ≤ N)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (r : Fin K) (tStar : Fin N)
    (xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool)) : Prop :=
  heardAliceBlock strat off L K hK r (xye.1, maskW1 off L r.val xye.2 tStar) =
  heardAliceBlock strat off L K hK r (xye.1, maskW0 off L r.val xye.2)

theorem world01_view_agree {T N L K off : ℕ}
    (hK : off + 2 * L * K ≤ N)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (r : Fin K) (tStar : Fin N) (htStar : tStar ∈ firstHalfAlice strat.schedule off L r.val)
    (tBob : Fin N) (htBob : inSecondHalf off L r.val tBob)
    (xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool))
    (hD : blockAgreeEvent hK strat r tStar xye) :
    world1BobView strat off L r.val tStar tBob xye =
    world0BobView strat off L r.val tStar tBob xye := by
  have hagr := (coupling_no_feedback_agreement strat off L K hK r xye.1 xye.2 tStar htStar).2.2 hD
  unfold world1BobView world0BobView
  apply Prod.ext; · rfl
  · funext u; dsimp only
    by_cases hu : u.val = tStar.val
    · rw [if_pos hu]
      have htu : (⟨u.val, lt_trans u.isLt tBob.isLt⟩ : Fin N) = tStar := Fin.ext hu
      rw [htu]
      have htA : strat.schedule tStar = false := (Finset.mem_filter.mp htStar).2.2
      unfold heardBob heard
      simp only [Fin.castLE_refl, htA, Bool.false_eq_true, ↓reduceIte]
      have h1 := strat.run_castLE xye.1.1 xye.1.2 (maskW1 off L r.val xye.2 tStar) tStar.isLt le_rfl (Fin.last tStar.val)
      have hcast : Fin.castLE tStar.isLt (Fin.last tStar.val) = tStar := Fin.ext rfl
      rw [hcast] at h1
      rw [h1, strat.run_last xye.1.1 xye.1.2 (maskW1 off L r.val xye.2 tStar) tStar]
      have he1t : maskW1 off L r.val xye.2 tStar tStar = true := by simp [maskW1]
      simp [he1t]
    · rw [if_neg hu]
      have hne : (⟨u.val, lt_trans u.isLt tBob.isLt⟩ : Fin N) ≠ tStar := fun h => hu (congrArg Fin.val h)
      have hlt : u.val < blockStart off L r.val + 2 * L := lt_trans u.isLt htBob.2
      exact hagr.2 ⟨u.val, lt_trans u.isLt tBob.isLt⟩ hlt hne

/-- **Lemma 7 (`lem:causality`): World-0 local causality and transfer to World 1.**
Pointwise World-0 to World-1 mutual information transfer:
`I(P_{odd, < m₀}; U_{tStar} | W_Bob^(1)) ≥ I(P_{odd, < m₀}; U_{tStar} | W_Bob^(0)) - 2 * (h_2(ζ) + ζ)`. -/
theorem world0_local_causality_and_transfer {T N L K off : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hTev : Even T)
    (hK : off + 2 * L * K ≤ N)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (r : Fin K) (tStar : Fin N) (htStar : tStar ∈ firstHalfAlice strat.schedule off L r.val)
    (tBob : Fin N) (htBob : inSecondHalf off L r.val tBob) :
    let P := jointLaw T N ε hε0.le hε1.le
    let U := fun xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
      strat.send xye.1.1 xye.1.2 tStar (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le)
    let P_odd := fun xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
      stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1)
    let W0 := world0BobView strat off L r.val tStar tBob
    let W1 := world1BobView strat off L r.val tStar tBob
    let ζ := distExpect P (fun xye => if blockAgreeEvent hK strat r tStar xye then (0 : ℝ) else 1)
    (condEntropy (P.map fun xye => (U xye, W0 xye)) -
     condEntropy (P.map fun xye => (U xye, (P_odd xye, W0 xye)))) -
    2 * (binaryEntropy ζ + ζ) ≤
    (condEntropy (P.map fun xye => (U xye, W1 xye)) -
     condEntropy (P.map fun xye => (U xye, (P_odd xye, W1 xye)))) :=
  mi_transfer_bool
    (jointLaw T N ε hε0.le hε1.le)
    (fun xye => strat.send xye.1.1 xye.1.2 tStar (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le))
    (fun xye => stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1))
    (world0BobView strat off L r.val tStar tBob)
    (world1BobView strat off L r.val tStar tBob)
    (blockAgreeEvent hK strat r tStar)
    (world01_view_agree hK strat r tStar htStar tBob htBob)

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
