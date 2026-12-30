import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SProt
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.ColorHash
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Floor
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Duality

/-! Theorem 4, Part 4: the hashing upper bound for Equality,
`E_EQ^Bob(r) ≤ log(1 + 2^{-r})` and `E_EQ^both(r + 1) ≤ log(1 + 2^{-r})` for integers `r ≥ 0`,
and the interpolation bound for non-integer `r`.

The single-copy protocol uses a uniformly random hash function `h : 𝒳 → {0,1}^r` (any pairwise
collision probability `2^{-r}` family works; the paper's inner-product hash is one) and a biased
public coin; the bound on `E_f` then follows from the finite-`k` converse at `k = 1`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 : Type} [Fintype 𝒳] [DecidableEq 𝒳]

/-- Equality `EQ(x, y) = 1[x = y]`. -/
def eqF (x y : 𝒳) : Bool := decide (x = y)

/-- The coin bias `q = 1/(1 + 2^{-r})`. -/
def qr (r : ℕ) : ℝ := 1 / (1 + (2 : ℝ) ^ (-(r : ℝ)))

lemma qr_pos (r : ℕ) : 0 < qr r := by unfold qr; positivity

lemma qr_le_one (r : ℕ) : qr r ≤ 1 := by
  unfold qr
  rw [div_le_one (by positivity)]
  linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (-(r : ℝ))]

lemma qr_mul (r : ℕ) : qr r * (1 + (2 : ℝ) ^ (-(r : ℝ))) = 1 := by
  unfold qr; field_simp

/-- Public randomness: a uniform hash function and an independent `q`-coin. -/
def hlaw (r : ℕ) : ProbDist ((𝒳 → Fin r → Bool) × Bool) where
  pmf hb := 1 / (Fintype.card (𝒳 → Fin r → Bool) : ℝ) * (if hb.2 then qr r else 1 - qr r)
  nonneg hb := by
    have := qr_le_one r
    have := qr_pos r
    split_ifs <;> positivity
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (0 : ℝ) < Fintype.card (𝒳 → Fin r → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp
    ring

/-- Bob's decision on the received hash `msg`. -/
def dec (r : ℕ) (hb : (𝒳 → Fin r → Bool) × Bool) (msg : Fin r → Bool) (y : 𝒳) : Bool :=
  decide (msg = hb.1 y) && hb.2

lemma card_hash (r : ℕ) : Fintype.card (Fin r → Bool) = 2 ^ r := by simp

/-- The decision is correct with probability exactly `q` on every input. -/
lemma dec_prob (r : ℕ) (x y : 𝒳) :
    (∑ hb : (𝒳 → Fin r → Bool) × Bool,
      if dec r hb (hb.1 x) y = eqF x y then (hlaw r).pmf hb else 0) = qr r := by
  classical
  set N : ℝ := (Fintype.card (𝒳 → Fin r → Bool) : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    have : ∀ h : 𝒳 → Fin r → Bool, (∑ b : Bool,
        if dec r (h, b) ((h, b).1 x) x = eqF x x then (hlaw r).pmf (h, b) else 0) = qr r / N := by
      intro h
      rw [Fintype.sum_bool]
      have e1 : dec r (h, true) ((h, true).1 x) x = eqF x x := by simp [dec, eqF]
      have e2 : ¬ dec r (h, false) ((h, false).1 x) x = eqF x x := by simp [dec, eqF]
      rw [if_pos e1, if_neg e2]
      show 1 / N * (if true = true then qr r else 1 - qr r) + 0 = qr r / N
      rw [if_pos rfl]; ring
    rw [Finset.sum_congr rfl fun h _ => this h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hN]
    field_simp [hN0.ne']
  · have hE : ((Finset.univ.filter fun h : 𝒳 → Fin r → Bool => h x = h y).card : ℝ) * 2 ^ r = N := by
      have := card_color_eq (Ω := 𝒳) (M := Fin r → Bool) hxy
      rw [card_hash] at this
      push_cast at this
      exact this
    have : ∀ h : 𝒳 → Fin r → Bool, (∑ b : Bool,
        if dec r (h, b) ((h, b).1 x) y = eqF x y then (hlaw r).pmf (h, b) else 0) =
          (if h x = h y then 0 else qr r / N) + (1 - qr r) / N := by
      intro h
      rw [Fintype.sum_bool]
      have e2 : dec r (h, false) ((h, false).1 x) y = eqF x y := by simp [dec, eqF, hxy]
      rw [if_pos e2]
      have hF : ¬ (false = true) := by decide
      by_cases hh : h x = h y
      · have e1 : ¬ dec r (h, true) ((h, true).1 x) y = eqF x y := by simp [dec, eqF, hxy, hh]
        rw [if_neg e1, if_pos hh]
        show 0 + 1 / N * (if false = true then qr r else 1 - qr r) = 0 + (1 - qr r) / N
        rw [if_neg hF]; ring
      · have e1 : dec r (h, true) ((h, true).1 x) y = eqF x y := by simp [dec, eqF, hxy, hh]
        rw [if_pos e1, if_neg hh]
        show 1 / N * (if true = true then qr r else 1 - qr r) +
            1 / N * (if false = true then qr r else 1 - qr r) = qr r / N + (1 - qr r) / N
        rw [if_pos rfl, if_neg hF]; ring
    rw [Finset.sum_congr rfl fun h _ => this h, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, nsmul_eq_mul]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (𝒳 → Fin r → Bool))) (fun h => h x = h y)
    rw [Finset.card_univ] at hsplit
    have hsplitR : ((Finset.univ.filter fun h : 𝒳 → Fin r → Bool => ¬ h x = h y).card : ℝ) =
        N - (Finset.univ.filter fun h : 𝒳 → Fin r → Bool => h x = h y).card := by
      rw [hN, ← hsplit]; push_cast; ring
    rw [hsplitR, ← hN]
    set E : ℝ := ((Finset.univ.filter fun h : 𝒳 → Fin r → Bool => h x = h y).card : ℝ)
    have ht : (2 : ℝ) ^ (-(r : ℝ)) * 2 ^ r = 1 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hEt : E = N * (2 : ℝ) ^ (-(r : ℝ)) := by
      calc E = E * ((2 : ℝ) ^ (-(r : ℝ)) * 2 ^ r) := by rw [ht, mul_one]
        _ = N * (2 : ℝ) ^ (-(r : ℝ)) := by rw [← hE]; ring
    rw [hEt]
    have hq := qr_mul r
    have e1 : (N - N * (2 : ℝ) ^ (-(r : ℝ))) * (qr r / N) = (1 - (2 : ℝ) ^ (-(r : ℝ))) * qr r := by
      field_simp
    have e2 : N * ((1 - qr r) / N) = 1 - qr r := by field_simp
    rw [e1, e2]
    linear_combination (-1 : ℝ) * hq

/-- The Bob-only single-copy hashing protocol (`r` bits). -/
def eqProtB (r : ℕ) : SProt (Fin 1 → 𝒳) (Fin 1 → 𝒳) (Fin 1 → Bool) where
  σ := (𝒳 → Fin r → Bool) × Bool
  law := hlaw r
  tree hb := DTree.sendA r (fun x => hb.1 (x 0))
    (fun msg => DTree.leaf (fun _ _ => false) (fun y _ => dec r hb msg (y 0)))

/-- The Both-local protocol: Bob also announces his decision (`r + 1` bits). -/
def eqProtBoth (r : ℕ) : SProt (Fin 1 → 𝒳) (Fin 1 → 𝒳) (Fin 1 → Bool) where
  σ := (𝒳 → Fin r → Bool) × Bool
  law := hlaw r
  tree hb := DTree.sendA r (fun x => hb.1 (x 0))
    (fun msg => DTree.sendB 1 (fun y _ => dec r hb msg (y 0))
      (fun bit => DTree.leaf (fun _ _ => bit 0) (fun _ _ => bit 0)))

lemma eqProtB_depth (r : ℕ) : (eqProtB (𝒳 := 𝒳) r).DepthLe r := fun hb =>
  (DTree.depth_sendA r _ _ 0 (fun _ => le_rfl)).trans (by simp)

lemma eqProtBoth_depth (r : ℕ) : (eqProtBoth (𝒳 := 𝒳) r).DepthLe (r + 1) := fun hb =>
  DTree.depth_sendA r _ _ 1 (fun _ => (DTree.depth_sendB 1 _ _ 0 (fun _ => le_rfl)).trans (by simp))

lemma fun_fin_one_eq {d : Bool} {z : Fin 1 → Bool} : (fun _ : Fin 1 => d) = z ↔ d = z 0 := by
  constructor
  · intro h; rw [← h]
  · intro h; funext i; rw [Fin.fin_one_eq_zero i, h]

lemma eqProtB_prob (r : ℕ) (x y : Fin 1 → 𝒳) :
    qr r ≤ (eqProtB r).prob x y (fun s => SProt.SuccOut .bobOnly s (fk eqF x y)) := by
  classical
  refine le_of_eq ?_
  rw [← dec_prob r (x 0) (y 0)]
  unfold SProt.prob eqProtB
  refine Finset.sum_congr rfl fun hb _ => ?_
  simp only [DTree.run_sendA, DTree.run, SProt.SuccOut, fk]
  congr 1
  exact propext (fun_fin_one_eq (z := fk eqF x y)).symm

lemma eqProtBoth_prob (r : ℕ) (x y : Fin 1 → 𝒳) :
    qr r ≤ (eqProtBoth r).prob x y (fun s => SProt.SuccOut .bothLocal s (fk eqF x y)) := by
  classical
  refine le_of_eq ?_
  rw [← dec_prob r (x 0) (y 0)]
  unfold SProt.prob eqProtBoth
  refine Finset.sum_congr rfl fun hb _ => ?_
  simp only [DTree.run_sendA, DTree.run_sendB, DTree.run, SProt.SuccOut, fk]
  congr 1
  exact propext ((and_self_iff).trans (fun_fin_one_eq (z := fk eqF x y))).symm

lemma neg_log2_qr (r : ℕ) : -log2 (qr r) = log2 (1 + (2 : ℝ) ^ (-(r : ℝ))) := by
  unfold qr log2
  rw [one_div, Real.log_inv, neg_div, neg_neg]

variable [Nonempty 𝒳]

/-- **Theorem 4, Part 4 (`Bob-only`).** For every finite `𝒳` and integer `r ≥ 0`,
`E_EQ^Bob(r) ≤ log(1 + 2^{-r})`. -/
theorem Ef_eq_bob_le (r : ℕ) :
    Ef (eqF (𝒳 := 𝒳)) .bobOnly r ≤ log2 (1 + (2 : ℝ) ^ (-(r : ℝ))) := by
  have h1 := converse_floor (k := 1) (eqF (𝒳 := 𝒳)) .bobOnly (r : ℝ) (Nat.cast_nonneg r)
  simp only [Nat.cast_one, one_mul, Nat.floor_natCast, div_one, neg_mul, one_mul] at h1
  have hp := SProt.le_pk (eqF (𝒳 := 𝒳)) .bobOnly (eqProtB r) (eqProtB_depth r) (qr r) (eqProtB_prob r)
  have hlog : log2 (qr r) ≤ log2 (pk (eqF (𝒳 := 𝒳)) .bobOnly 1 r) := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (qr_pos r) hp) (Real.log_nonneg (by norm_num))
  rw [← neg_log2_qr]
  linarith

/-- **Theorem 4, Part 4 (`Both-local`).** For every finite `𝒳` and integer `r ≥ 0`,
`E_EQ^both(r + 1) ≤ log(1 + 2^{-r})`. -/
theorem Ef_eq_both_le (r : ℕ) :
    Ef (eqF (𝒳 := 𝒳)) .bothLocal ((r : ℝ) + 1) ≤ log2 (1 + (2 : ℝ) ^ (-(r : ℝ))) := by
  have h1 := converse_floor (k := 1) (eqF (𝒳 := 𝒳)) .bothLocal ((r : ℝ) + 1) (by positivity)
  have hfl : ⌊(r : ℝ) + 1⌋₊ = r + 1 := by
    rw [show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  simp only [Nat.cast_one, div_one, neg_mul, one_mul] at h1
  rw [hfl] at h1
  have hp := SProt.le_pk (eqF (𝒳 := 𝒳)) .bothLocal (eqProtBoth r) (eqProtBoth_depth r) (qr r)
    (eqProtBoth_prob r)
  have hlog : log2 (qr r) ≤ log2 (pk (eqF (𝒳 := 𝒳)) .bothLocal 1 (r + 1)) := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (qr_pos r) hp) (Real.log_nonneg (by norm_num))
  rw [← neg_log2_qr]
  linarith

/-- **Theorem 4, Part 4 (interpolation).** For integers `m ≥ 0` and `θ ∈ [0, 1]`,
`E_EQ^Bob(m + θ)` is at most the linear interpolation of `log(1 + 2^{-m})` and
`log(1 + 2^{-(m+1)})`. -/
theorem Ef_eq_bob_interp (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Ef (eqF (𝒳 := 𝒳)) .bobOnly ((m : ℝ) + θ) ≤
      (1 - θ) * log2 (1 + (2 : ℝ) ^ (-(m : ℝ))) +
        θ * log2 (1 + (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ))) := by
  have hc := (Ef_convex (eqF (𝒳 := 𝒳)) .bobOnly).2 (Set.mem_Ici.mpr (Nat.cast_nonneg m))
    (Set.mem_Ici.mpr (Nat.cast_nonneg (m + 1))) (show 0 ≤ 1 - θ by linarith) h0 (by ring)
  simp only [smul_eq_mul] at hc
  have e : (1 - θ) * (m : ℝ) + θ * ((m + 1 : ℕ) : ℝ) = (m : ℝ) + θ := by push_cast; ring
  rw [e] at hc
  refine hc.trans ?_
  have hb := Ef_eq_bob_le (𝒳 := 𝒳) m
  have hb' := Ef_eq_bob_le (𝒳 := 𝒳) (m + 1)
  have : 0 ≤ 1 - θ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hb this, mul_le_mul_of_nonneg_left hb' h0]

/-- The paper's instance: Equality on `{0,1}^n`. -/
theorem Ef_EQn_bounds (n r : ℕ) :
    Ef (eqF (𝒳 := Fin n → Bool)) .bobOnly r ≤ log2 (1 + (2 : ℝ) ^ (-(r : ℝ))) ∧
      Ef (eqF (𝒳 := Fin n → Bool)) .bothLocal ((r : ℝ) + 1) ≤
        log2 (1 + (2 : ℝ) ^ (-(r : ℝ))) :=
  ⟨Ef_eq_bob_le r, Ef_eq_both_le r⟩

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
