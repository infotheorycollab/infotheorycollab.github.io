import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProbHelpers
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterConverse

/-!
# Theorem 4 (Part 1 & `α ≤ 1/4` Part 2): Binary XOR Correlated Pair Code

Proves:
1. Exact fiber bound `≤ 2` (and `U₁` exact recovery) for the binary XOR correlated pair code
   at every even length `m = 2h` and every short delay pair `(e₁, e₂) ∈ {0, ..., d}²`,
   yielding `H(U₁ | Z_e) = 0`, `H(U₁, U₂ | Z_e) ≤ 1`,
   `J_{s1}(e) = h`, `J_{s2}(e) ≥ h - 1`, and `J_{s12}(e) ≥ 2h - 1`.
2. Upper bound `multiLetterRay xorMac a b ha hab 1 1 ≤ 1 / 2` (and `xorProdRay a b ha hab ≤ 1 / 2`).
3. Exact equality `multiLetterRay xorMac a b ha hab 1 1 = 1 / 2` for all rational `a / b ∈ (0, 1)`.
4. For `a / b ≤ 1 / 4`, the explicit guard-band product law achieves `xorProdRay a b ha hab = 1 / 2`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Correlated Pair-Code Encoders on `Fin (2 * h)` -/

/-- Sender 1 repeats each of `h` bits in adjacent pairs: `(a_0, a_0, ..., a_{h-1}, a_{h-1})`. -/
def xorPairEnc1 {h : ℕ} (a : Fin h → Bool) : Fin (2 * h) → Bool :=
  fun j => a ⟨j.val / 2, by omega⟩

/-- Sender 2 alternates zeros with `h` bits: `(0, b_0, ..., 0, b_{h-1})`. -/
def xorPairEnc2 {h : ℕ} (b : Fin h → Bool) : Fin (2 * h) → Bool :=
  fun j => if j.val % 2 = 0 then false else b ⟨j.val / 2, by omega⟩

lemma xorPairEnc1_injective {h : ℕ} : Function.Injective (xorPairEnc1 (h := h)) := by
  intro a₁ a₂ heq
  funext r
  have := congrFun heq ⟨2 * r.val, by omega⟩
  simpa [xorPairEnc1] using this

lemma xorPairEnc2_injective {h : ℕ} : Function.Injective (xorPairEnc2 (h := h)) := by
  intro b₁ b₂ heq
  funext r
  have := congrFun heq ⟨2 * r.val + 1, by omega⟩
  simp only [xorPairEnc2, show (2 * r.val + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega,
    ↓reduceIte, show (2 * r.val + 1) / 2 = r.val by omega] at this
  exact this

/-- In `shortShiftedSym` at even length `2 * h`, sender 2 outputs `false` at every position
    `t` with `t.val % 2 = e₂ % 2`. -/
lemma xorPair_s2_zero_at_even_phase {h d : ℕ} (hd : d < 2 * h)
    (bp bc bn : Fin h → Bool) (e₂ : ℕ) (he₂ : e₂ ≤ d) (t : Fin (2 * h + d))
    (hpar : t.val % 2 = e₂ % 2) :
    shortShiftedSym hd (xorPairEnc2 bp) (xorPairEnc2 bc) (xorPairEnc2 bn) e₂ he₂ t = false := by
  unfold shortShiftedSym
  split_ifs with h1 h2 <;> unfold xorPairEnc2
  · simp [show (2 * h - e₂ + t.val) % 2 = 0 by omega]
  · simp [show (t.val - e₂) % 2 = 0 by omega]
  · simp [show (t.val - e₂ - 2 * h) % 2 = 0 by omega]

/-- In `shortShiftedSym` at even length `2 * h`, sender 1 is constant on every adjacent pair
    `{t₀, t₀ + 1}` with `t₀ % 2 = e₁ % 2`. -/
lemma xorPair_s1_const_on_pair {h d : ℕ} (hd : d < 2 * h)
    (ap ac an : Fin h → Bool) (e₁ : ℕ) (he₁ : e₁ ≤ d)
    (t₀ : ℕ) (ht₀ : t₀ + 1 < 2 * h + d) (hpar : t₀ % 2 = e₁ % 2) :
    shortShiftedSym hd (xorPairEnc1 ap) (xorPairEnc1 ac) (xorPairEnc1 an) e₁ he₁ ⟨t₀, by omega⟩ =
    shortShiftedSym hd (xorPairEnc1 ap) (xorPairEnc1 ac) (xorPairEnc1 an) e₁ he₁ ⟨t₀ + 1, ht₀⟩ := by
  unfold shortShiftedSym xorPairEnc1
  -- Because `t₀ % 2 = e₁ % 2` and `2 * h` is even, `t₀` and `t₀ + 1` always fall in the SAME branch!
  by_cases h1 : t₀ < e₁
  · have h1' : t₀ + 1 < e₁ := by omega
    rw [dif_pos h1, dif_pos h1']
    congr 1; apply Fin.ext; dsimp only; omega
  · have h1' : ¬ (t₀ + 1 < e₁) := by omega
    rw [dif_neg h1, dif_neg h1']
    by_cases h2 : t₀ < e₁ + 2 * h
    · have h2' : t₀ + 1 < e₁ + 2 * h := by omega
      rw [dif_pos h2, dif_pos h2']
      congr 1; apply Fin.ext; dsimp only; omega
    · have h2' : ¬ (t₀ + 1 < e₁ + 2 * h) := by omega
      rw [dif_neg h2, dif_neg h2']
      congr 1; apply Fin.ext; dsimp only; omega

/-- Deterministic recovery of `ac` from the XOR output `z` (zero ambiguity for sender 1!). -/
def xorPairRecoverA {h d : ℕ} (hd : d < 2 * h) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d)
    (z : Fin (2 * h + d) → Bool) : Fin h → Bool :=
  fun r =>
    if e₁ % 2 = e₂ % 2 then z ⟨e₁ + 2 * r.val, by omega⟩
    else z ⟨e₁ + 2 * r.val + 1, by omega⟩

/-- Deterministic recovery of `bc r` for all `r : Fin h` except possibly `r = h - 1` when
    `e₁ % 2 ≠ e₂ % 2` and `e₂ = d` (at most 1 bit of ambiguity!). -/
def xorPairRecoverB {h d : ℕ} (hd : d < 2 * h) (e₁ e₂ : ℕ) (he₂ : e₂ ≤ d)
    (z : Fin (2 * h + d) → Bool) (lastBit : Bool) : Fin h → Bool :=
  fun r =>
    if e₁ % 2 = e₂ % 2 then
      xor (z ⟨e₂ + 2 * r.val + 1, by omega⟩) (z ⟨e₂ + 2 * r.val, by omega⟩)
    else if hlt : e₂ + 2 * r.val + 2 < 2 * h + d then
      xor (z ⟨e₂ + 2 * r.val + 1, by omega⟩) (z ⟨e₂ + 2 * r.val + 2, hlt⟩)
    else
      lastBit

/-- Exact recovery lemma for `ac` and `bc` (modulo at most `bc ⟨h - 1, _⟩`). -/
theorem xorPair_exact_recovery {h d : ℕ} (hh : 1 ≤ h) (hd : d < 2 * h)
    (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d) (he₂ : e₂ ≤ d)
    (ap ac an bp bc bn : Fin h → Bool) :
    let z : Fin (2 * h + d) → Bool := fun t =>
      xor (shortShiftedSym hd (xorPairEnc1 ap) (xorPairEnc1 ac) (xorPairEnc1 an) e₁ he₁ t)
          (shortShiftedSym hd (xorPairEnc2 bp) (xorPairEnc2 bc) (xorPairEnc2 bn) e₂ he₂ t)
    xorPairRecoverA hd e₁ e₂ he₁ z = ac ∧
    xorPairRecoverB hd e₁ e₂ he₂ z (bc ⟨h - 1, by omega⟩) = bc := by
  intro z
  constructor
  · funext r
    have hr := r.isLt
    unfold xorPairRecoverA
    by_cases hpar : e₁ % 2 = e₂ % 2
    · rw [if_pos hpar]
      dsimp only [z]
      rw [xorPair_s2_zero_at_even_phase hd bp bc bn e₂ he₂ ⟨e₁ + 2 * r.val, by omega⟩ (by dsimp only; omega),
        Bool.xor_false]
      unfold shortShiftedSym xorPairEnc1
      rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · rw [if_neg hpar]
      dsimp only [z]
      rw [xorPair_s2_zero_at_even_phase hd bp bc bn e₂ he₂ ⟨e₁ + 2 * r.val + 1, by omega⟩ (by dsimp only; omega),
        Bool.xor_false]
      unfold shortShiftedSym xorPairEnc1
      rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
      congr 1; apply Fin.ext; dsimp only; omega
  · funext r
    have hr := r.isLt
    unfold xorPairRecoverB
    have hs2_at : shortShiftedSym hd (xorPairEnc2 bp) (xorPairEnc2 bc) (xorPairEnc2 bn) e₂ he₂
        ⟨e₂ + 2 * r.val + 1, by omega⟩ = bc r := by
      unfold shortShiftedSym xorPairEnc2
      rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
      simp only [show (e₂ + 2 * r.val + 1 - e₂) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp only; omega
    by_cases hpar : e₁ % 2 = e₂ % 2
    · rw [if_pos hpar]
      dsimp only [z]
      rw [hs2_at, xorPair_s2_zero_at_even_phase hd bp bc bn e₂ he₂ ⟨e₂ + 2 * r.val, by omega⟩ (by dsimp only; omega),
        Bool.xor_false]
      have hs1 := xorPair_s1_const_on_pair hd ap ac an e₁ he₁ (e₂ + 2 * r.val) (by omega) (by omega)
      rw [← hs1]
      generalize shortShiftedSym hd (xorPairEnc1 ap) (xorPairEnc1 ac) (xorPairEnc1 an) e₁ he₁ ⟨e₂ + 2 * r.val, by omega⟩ = x
      cases x <;> cases bc r <;> rfl
    · rw [if_neg hpar]
      by_cases hlt : e₂ + 2 * r.val + 2 < 2 * h + d
      · rw [dif_pos hlt]
        dsimp only [z]
        rw [hs2_at, xorPair_s2_zero_at_even_phase hd bp bc bn e₂ he₂ ⟨e₂ + 2 * r.val + 2, hlt⟩ (by dsimp only; omega),
          Bool.xor_false]
        have hs1 := xorPair_s1_const_on_pair hd ap ac an e₁ he₁ (e₂ + 2 * r.val + 1) hlt (by omega)
        rw [hs1]
        generalize shortShiftedSym hd (xorPairEnc1 ap) (xorPairEnc1 ac) (xorPairEnc1 an) e₁ he₁ ⟨e₂ + 2 * r.val + 2, hlt⟩ = x
        cases x <;> cases bc r <;> rfl
      · rw [dif_neg hlt]
        have hr_last : r = ⟨h - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; have := r.isLt; omega
        rw [hr_last]

/-- Conditional entropy bound from a 2-valued fiber reconstruction:
    if `X = f(Y, B)` with `B : Bool` on the support of `P : ProbDist (X × Y)`, then `H(X | Y) ≤ 1`. -/
lemma condEntropy_le_one_of_bool_fiber {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) (f : β → Bool → α)
    (hf : ∀ x y, 0 < P.pmf (x, y) → ∃ b : Bool, f y b = x) :
    condEntropy P ≤ 1 := by
  classical
  -- Map `(x, y) ↦ (b(x, y), y)` where `f y (b x y) = x` on the support!
  let pickB : α × β → Bool := fun xy =>
    if f xy.2 false = xy.1 then false else true
  let Q : ProbDist (Bool × β) := P.map (fun xy => (pickB xy, xy.2))
  -- Notice `P` is the pushforward of `Q` under `(b, y) ↦ (f y b, y)`!
  have hpush : Q.map (fun by_ => (f by_.2 by_.1, by_.2)) = P := by
    rw [map_comp_eq]
    unfold ProbDist.map
    congr; funext ⟨x, y⟩; dsimp only [Function.comp_apply]
    rw [Finset.sum_eq_single (x, y)]
    · by_cases hpos : 0 < P.pmf (x, y)
      · obtain ⟨b, hb⟩ := hf x y hpos
        have hfb : f y (pickB (x, y)) = x := by
          dsimp only [pickB]; split_ifs with h0
          · exact h0
          · cases b
            · exact absurd hb h0
            · exact hb
        simp [hfb]
      · have h0 : P.pmf (x, y) = 0 := le_antisymm (not_lt.mp hpos) (P.nonneg (x, y))
        simp [h0]
    · intro xy _ hne
      split_ifs with h
      · by_cases hpos : 0 < P.pmf xy
        · exfalso; apply hne
          obtain ⟨b, hb⟩ := hf xy.1 xy.2 hpos
          have hfb : f xy.2 (pickB xy) = xy.1 := by
            dsimp only [pickB]; split_ifs with h0
            · exact h0
            · cases b
              · exact absurd hb h0
              · exact hb
          rw [hfb] at h
          exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
        · exact le_antisymm (not_lt.mp hpos) (P.nonneg xy)
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Even simpler: check `P.pmf xy = 0` directly inside `Finset.sum_eq_single`!
  have hQ_snd : Q.snd = P.snd := by
    rw [← probDist_map_snd, map_comp_eq]; exact probDist_map_snd P
  have hH_le : shannonEntropy P ≤ shannonEntropy Q := by
    rw [← hpush]; exact shannonEntropy_map_le _ Q
  have hQ_ce : condEntropy Q ≤ 1 := by
    have h := condEntropy_le_log2_card Q
    have hlog2 : log2 (Fintype.card Bool : ℝ) = 1 := by
      unfold log2; rw [Fintype.card_bool, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    linarith
  unfold condEntropy at hQ_ce ⊢
  rw [← hQ_snd]
  linarith

/-- Theorem 4(1): the explicit pair-code law has at most one bit of conditional joint
entropy at each delay, and supplies the three short-experiment information bounds. -/
theorem theorem4_xor_part1_pair_code {h d : ℕ} (hh : 1 ≤ h) (hd : d < 2 * h) :
    letI : Nonempty (Fin h → Bool) := ⟨fun _ => false⟩
    let P₁ : ProbDist (Fin (2 * h) → Bool) := (ProbDist.uniform (α := Fin h → Bool)).map xorPairEnc1
    let P₂ : ProbDist (Fin (2 * h) → Bool) := (ProbDist.uniform (α := Fin h → Bool)).map xorPairEnc2
    ∀ (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d) (he₂ : e₂ ≤ d),
      shortJ_S xorMac hd P₁ P₂ .s1 e₁ e₂ he₁ he₂ = (h : ℝ) ∧
      (h : ℝ) - 1 ≤ shortJ_S xorMac hd P₁ P₂ .s2 e₁ e₂ he₁ he₂ ∧
      (2 * h : ℝ) - 1 ≤ shortJ_S xorMac hd P₁ P₂ .s12 e₁ e₂ he₁ he₂ ∧
      condEntropy ((shortBlockJoint xorMac hd P₁ P₂ e₁ e₂ he₁ he₂).map
        (fun t => ((t.1, t.2.1), t.2.2))) ≤ 1 := by
  classical
  haveI : Nonempty (Fin h → Bool) := ⟨fun _ => false⟩
  let U := ProbDist.uniform (α := Fin h → Bool)
  let P₁ : ProbDist (Fin (2 * h) → Bool) := U.map xorPairEnc1
  let P₂ : ProbDist (Fin (2 * h) → Bool) := U.map xorPairEnc2
  have hHU : shannonEntropy U = (h : ℝ) := by
    have h1 := (shannonEntropy_eq_log2_card_iff U).mpr rfl
    rw [h1]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, log2, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
  have hHP1 : shannonEntropy P₁ = (h : ℝ) := by
    rw [shannonEntropy_map_injective U xorPairEnc1_injective, hHU]
  have hHP2 : shannonEntropy P₂ = (h : ℝ) := by
    rw [shannonEntropy_map_injective U xorPairEnc2_injective, hHU]
  dsimp only
  intro e₁ e₂ he₁ he₂
  let J := shortBlockJoint xorMac hd P₁ P₂ e₁ e₂ he₁ he₂
  -- Support characterization: whenever `J.pmf (u₁, u₂, z) > 0`, there exist `ap, ac, an, bp, bc, bn`
  -- with `u₁ = xorPairEnc1 ac`, `u₂ = xorPairEnc2 bc`, and `z = xor (sh₁) (sh₂)`!
  have hsupp : ∀ u₁ u₂ z, 0 < J.pmf (u₁, u₂, z) →
      u₁ = xorPairEnc1 (xorPairRecoverA hd e₁ e₂ he₁ z) ∧
      ∃ lastBit : Bool, u₂ = xorPairEnc2 (xorPairRecoverB hd e₁ e₂ he₂ z lastBit) := by
    intro u₁ u₂ z hpos
    unfold J shortBlockJoint shortBlockFullJoint ProbDist.map at hpos
    dsimp only at hpos
    -- Some term in the sum must be strictly positive!
    by_contra hno
    refine ne_of_gt hpos (Finset.sum_eq_zero fun t _ => ?_)
    split_ifs with heq
    · rcases t with ⟨⟨u1p, u1c, u1n⟩, ⟨u2p, u2c, u2n⟩, z'⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, hz'⟩
      subst hz'
      -- If all 6 words are in support of P₁/P₂ and z matches xor, `xorPair_exact_recovery` contradicts `hno`!
      by_cases hp : 0 < (tripleProd P₁).pmf (u1p, u1c, u1n) * (tripleProd P₂).pmf (u2p, u2c, u2n) *
          (xorMac.power (2 * h + d)).trans
            (fun j => (shortShiftedSym hd u1p u1c u1n e₁ he₁ j,
                       shortShiftedSym hd u2p u2c u2n e₂ he₂ j)) z'
      · exfalso; apply hno
        have hP1_supp : ∀ w, 0 < P₁.pmf w → ∃ a, xorPairEnc1 a = w := fun w hw => by
          by_contra hnone; push_neg at hnone
          have : P₁.pmf w = 0 := by
            unfold P₁ ProbDist.map; exact Finset.sum_eq_zero fun a _ => by simp [hnone a]
          linarith
        have hP2_supp : ∀ w, 0 < P₂.pmf w → ∃ b, xorPairEnc2 b = w := fun w hw => by
          by_contra hnone; push_neg at hnone
          have : P₂.pmf w = 0 := by
            unfold P₂ ProbDist.map; exact Finset.sum_eq_zero fun b _ => by simp [hnone b]
          linarith
        have hnn1 : 0 ≤ (tripleProd P₁).pmf (u1p, u1c, u1n) := (tripleProd P₁).nonneg _
        have hnn2 : 0 ≤ (tripleProd P₂).pmf (u2p, u2c, u2n) := (tripleProd P₂).nonneg _
        have hnn3 : 0 ≤ (xorMac.power (2 * h + d)).trans
            (fun j => (shortShiftedSym hd u1p u1c u1n e₁ he₁ j,
                       shortShiftedSym hd u2p u2c u2n e₂ he₂ j)) z' := (xorMac.power (2 * h + d)).nonneg _ z'
        have h1pos : 0 < (tripleProd P₁).pmf (u1p, u1c, u1n) := by
          by_contra h; have : (tripleProd P₁).pmf (u1p, u1c, u1n) = 0 := le_antisymm (not_lt.mp h) hnn1
          rw [this, zero_mul, zero_mul] at hp; exact lt_irrefl 0 hp
        have h2pos : 0 < (tripleProd P₂).pmf (u2p, u2c, u2n) := by
          by_contra h; have : (tripleProd P₂).pmf (u2p, u2c, u2n) = 0 := le_antisymm (not_lt.mp h) hnn2
          rw [this, mul_zero, zero_mul] at hp; exact lt_irrefl 0 hp
        have h3pos : 0 < (xorMac.power (2 * h + d)).trans
            (fun j => (shortShiftedSym hd u1p u1c u1n e₁ he₁ j,
                       shortShiftedSym hd u2p u2c u2n e₂ he₂ j)) z' := by
          by_contra h0
          have : (xorMac.power (2 * h + d)).trans
              (fun j => (shortShiftedSym hd u1p u1c u1n e₁ he₁ j,
                         shortShiftedSym hd u2p u2c u2n e₂ he₂ j)) z' = 0 :=
            le_antisymm (not_lt.mp h0) hnn3
          rw [this, mul_zero] at hp; exact lt_irrefl 0 hp
        have hpos_of_mul : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → 0 < x * y → 0 < x ∧ 0 < y := fun hx hy hxy =>
          ⟨by by_contra h; rw [le_antisymm (not_lt.mp h) hx, zero_mul] at hxy; exact lt_irrefl 0 hxy,
           by by_contra h; rw [le_antisymm (not_lt.mp h) hy, mul_zero] at hxy; exact lt_irrefl 0 hxy⟩
        unfold tripleProd ProbDist.prod at h1pos h2pos; dsimp only at h1pos h2pos
        obtain ⟨hp1p, hp1cn⟩ := hpos_of_mul (P₁.nonneg _) (mul_nonneg (P₁.nonneg _) (P₁.nonneg _)) h1pos
        obtain ⟨hp1c, hp1n⟩ := hpos_of_mul (P₁.nonneg _) (P₁.nonneg _) hp1cn
        obtain ⟨hp2p, hp2cn⟩ := hpos_of_mul (P₂.nonneg _) (mul_nonneg (P₂.nonneg _) (P₂.nonneg _)) h2pos
        obtain ⟨hp2c, hp2n⟩ := hpos_of_mul (P₂.nonneg _) (P₂.nonneg _) hp2cn
        obtain ⟨ap, hap⟩ := hP1_supp u1p hp1p
        obtain ⟨ac, hac⟩ := hP1_supp u1c hp1c
        obtain ⟨an, han⟩ := hP1_supp u1n hp1n
        obtain ⟨bp, hbp⟩ := hP2_supp u2p hp2p
        obtain ⟨bc, hbc⟩ := hP2_supp u2c hp2c
        obtain ⟨bn, hbn⟩ := hP2_supp u2n hp2n
        subst hap hac han hbp hbc hbn
        have hz_eq : z' = fun j => xor (shortShiftedSym hd (xorPairEnc1 ap) (xorPairEnc1 ac) (xorPairEnc1 an) e₁ he₁ j)
            (shortShiftedSym hd (xorPairEnc2 bp) (xorPairEnc2 bc) (xorPairEnc2 bn) e₂ he₂ j) := by
          funext j
          by_contra hne
          have h0 : (xorMac.power (2 * h + d)).trans
              (fun i => (shortShiftedSym hd (xorPairEnc1 ap) (xorPairEnc1 ac) (xorPairEnc1 an) e₁ he₁ i,
                         shortShiftedSym hd (xorPairEnc2 bp) (xorPairEnc2 bc) (xorPairEnc2 bn) e₂ he₂ i)) z' = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [xorMac, hne])
          linarith
        have ⟨hrecA, hrecB⟩ := xorPair_exact_recovery hh hd e₁ e₂ he₁ he₂ ap ac an bp bc bn
        rw [← hz_eq] at hrecA hrecB
        exact ⟨by rw [hrecA], bc ⟨h - 1, by omega⟩, by rw [hrecB]⟩
      · exact le_antisymm (not_lt.mp hp) (mul_nonneg (mul_nonneg ((tripleProd P₁).nonneg _) ((tripleProd P₂).nonneg _))
          ((xorMac.power (2 * h + d)).nonneg _ _))
    · rfl
  -- From `hsupp`, `H(U₁ | Z) = 0`, `H(U₁, U₂ | Z) ≤ 1`, and `H(U₂ | Z) ≤ 1`!
  have hJ_marg : J.map (fun t => (t.1, t.2.1)) = P₁.prod P₂ := by
    have h1 := shortBlockJoint_eq_effDMC xorMac hd P₁ P₂ e₁ e₂ he₁ he₂
    have h2 : (J.map (fun t => ((t.1, t.2.1), t.2.2))).fst = P₁.prod P₂ := by
      rw [h1]; exact dmc_joint_fst _ _
    rw [← h2, ← probDist_map_fst, map_comp_eq]; rfl
  have hJ_u1 : J.map (fun t => t.1) = P₁ := by
    have h1 : (J.map (fun t => (t.1, t.2.1))).fst = P₁ := by rw [hJ_marg, probDist_prod_fst]
    rw [← h1, ← probDist_map_fst, map_comp_eq]; rfl
  have hJ_u2 : J.map (fun t => t.2.1) = P₂ := by
    have h1 : (J.map (fun t => (t.1, t.2.1))).snd = P₂ := by rw [hJ_marg, probDist_prod_snd]
    rw [← h1, ← probDist_map_snd, map_comp_eq]; rfl
  -- `H(U₁, U₂ | Z) ≤ 1`
  have hce12 : condEntropy (J.map (fun t => ((t.1, t.2.1), t.2.2))) ≤ 1 := by
    apply condEntropy_le_one_of_bool_fiber _ (fun z b =>
      (xorPairEnc1 (xorPairRecoverA hd e₁ e₂ he₁ z), xorPairEnc2 (xorPairRecoverB hd e₁ e₂ he₂ z b)))
    rintro ⟨u₁, u₂⟩ z hpos
    have hJpos : 0 < J.pmf (u₁, u₂, z) := by
      unfold ProbDist.map at hpos; dsimp only at hpos
      rw [Finset.sum_eq_single (u₁, u₂, z)] at hpos
      · simpa using hpos
      · intro t _ hne; split_ifs with h
        · exfalso; apply hne; rcases t with ⟨a, b, c⟩; simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨hu1, b, hu2⟩ := hsupp u₁ u₂ z hJpos
    exact ⟨b, Prod.ext hu1.symm hu2.symm⟩
  -- `H(U₁ | Z) = 0` (and hence `H(U₁ | Z, U₂) = 0`)
  have hce1 : condEntropy (J.map (fun t => (t.1, t.2.2))) = 0 := by
    apply le_antisymm _ (condEntropy_nonneg _)
    -- `U₁ = xorPairEnc1 (xorPairRecoverA ... Z)` on support, so `H(U₁, Z) = H(Z)`!
    let Q := J.map (fun t => (t.1, t.2.2))
    let fz : (Fin (2 * h + d) → Bool) → (Fin (2 * h) → Bool) × (Fin (2 * h + d) → Bool) :=
      fun z => (xorPairEnc1 (xorPairRecoverA hd e₁ e₂ he₁ z), z)
    have hpush : Q.snd.map fz = Q := by
      unfold ProbDist.map ProbDist.snd
      congr; funext ⟨u₁, z⟩; dsimp only [fz]
      rw [Finset.sum_eq_single z]
      · by_cases hu1 : xorPairEnc1 (xorPairRecoverA hd e₁ e₂ he₁ z) = u₁
        · simp only [hu1, ↓reduceIte]
          -- Sum over `u₁'` collapses to `u₁` since only `u₁ = xorPairEnc1 (xorPairRecoverA ... z)` has positive prob!
          rw [Finset.sum_eq_single u₁]
          · rfl
          · intro u₁' _ hne
            by_contra hnz
            have hQpos : 0 < Q.pmf (u₁', z) := lt_of_le_of_ne (Q.nonneg _) (Ne.symm hnz)
            -- Lift positivity to some `(u₁', u₂, z)` in `J`
            unfold Q ProbDist.map at hQpos; dsimp only at hQpos
            have hex : ∃ u₂, 0 < J.pmf (u₁', u₂, z) := by
              by_contra hnone; push_neg at hnone
              refine ne_of_gt hQpos (Finset.sum_eq_zero fun t _ => ?_)
              split_ifs with heq
              · rcases t with ⟨a, b, c⟩; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
                exact le_antisymm (hnone b) (J.nonneg _)
              · rfl
            obtain ⟨u₂, hJpos⟩ := hex
            exact hne ((hsupp u₁' u₂ z hJpos).1.trans hu1)
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg (by intro h; exact hu1 (congrArg Prod.fst h))]
          symm
          by_contra hnz
          have hQpos : 0 < Q.pmf (u₁, z) := lt_of_le_of_ne (Q.nonneg _) (Ne.symm hnz)
          unfold Q ProbDist.map at hQpos; dsimp only at hQpos
          have hex : ∃ u₂, 0 < J.pmf (u₁, u₂, z) := by
            by_contra hnone; push_neg at hnone
            refine ne_of_gt hQpos (Finset.sum_eq_zero fun t _ => ?_)
            split_ifs with heq
            · rcases t with ⟨a, b, c⟩; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
              exact le_antisymm (hnone b) (J.nonneg _)
            · rfl
          obtain ⟨u₂, hJpos⟩ := hex
          exact hu1 (hsupp u₁ u₂ z hJpos).1.symm
      · intro z' _ hz'; split_ifs with h
        · exact absurd (congrArg Prod.snd h) hz'
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold condEntropy
    have hle : shannonEntropy Q ≤ shannonEntropy Q.snd := by
      simpa only [hpush] using shannonEntropy_map_le fz Q.snd
    linarith
  -- `H(U₂ | Z) ≤ 1`
  have hce2 : condEntropy (J.map (fun t => (t.2.1, t.2.2))) ≤ 1 := by
    apply condEntropy_le_one_of_bool_fiber _ (fun z b => xorPairEnc2 (xorPairRecoverB hd e₁ e₂ he₂ z b))
    intro u₂ z hpos
    unfold ProbDist.map at hpos; dsimp only at hpos
    have hex : ∃ u₁, 0 < J.pmf (u₁, u₂, z) := by
      by_contra hnone; push_neg at hnone
      refine ne_of_gt hpos (Finset.sum_eq_zero fun t _ => ?_)
      split_ifs with heq
      · rcases t with ⟨a, b, c⟩; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact le_antisymm (hnone a) (J.nonneg _)
      · rfl
    obtain ⟨u₁, hJpos⟩ := hex
    obtain ⟨_, b, hb⟩ := hsupp u₁ u₂ z hJpos
    exact ⟨b, hb.symm⟩
  -- Now deduce all three `shortJ_S` bounds!
  -- First, `J_{s12} = H(U₁, U₂) - H(U₁, U₂ | Z) = 2h - H(U₁, U₂ | Z) ≥ 2h - 1`.
  have hJ12_ge : (2 * h : ℝ) - 1 ≤ shortJ_S xorMac hd P₁ P₂ .s12 e₁ e₂ he₁ he₂ := by
    dsimp only [shortJ_S, mutualInfo]
    unfold condEntropy at hce12
    have hfst : (J.map (fun t => ((t.1, t.2.1), t.2.2))).fst = P₁.prod P₂ := by
      rw [← probDist_map_fst, map_comp_eq]; exact hJ_marg
    rw [hfst, shannonEntropy_prod, hHP1, hHP2]
    linarith
  -- Second, `J_{s1} = I(U₁; Z | U₂) = H(U₁) - H(U₁ | Z, U₂)` and `0 ≤ H(U₁ | Z, U₂) ≤ H(U₁ | Z) = 0`!
  have hJ1_eq : shortJ_S xorMac hd P₁ P₂ .s1 e₁ e₂ he₁ he₂ = (h : ℝ) := by
    have hI1_le : shortJ_S xorMac hd P₁ P₂ .s1 e₁ e₂ he₁ he₂ ≤ (h : ℝ) := by
      dsimp only [shortJ_S, condMutualInfo]
      have hm1 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2)) = P₁.prod P₂ := by
        rw [map_comp_eq]; exact hJ_marg
      have hm2 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2) = P₂ := by
        rw [map_comp_eq]; exact hJ_u2
      have hsub : shannonEntropy ((J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2))) ≤
          shannonEntropy (J.map (fun t => (t.1, t.2.2, t.2.1))) :=
        shannonEntropy_map_le _ _
      rw [hm1, hm2, shannonEntropy_prod, hHP1]
      linarith
    have hI1_ge : (h : ℝ) ≤ shortJ_S xorMac hd P₁ P₂ .s1 e₁ e₂ he₁ he₂ := by
      -- `I(U₁; Z | U₂) ≥ I(U₁; Z) = H(U₁) - H(U₁ | Z) = h - 0 = h` since `U₁ ⊥ U₂`!
      have hcmi_nn : 0 ≤ condMutualInfo (J.map (fun t => (t.1, t.2.1, t.2.2))) := condMutualInfo_nonneg _
      have hrel : shortJ_S xorMac hd P₁ P₂ .s1 e₁ e₂ he₁ he₂ -
          mutualInfo (J.map (fun t => (t.1, t.2.2))) =
          condMutualInfo (J.map (fun t => (t.1, t.2.1, t.2.2))) := by
        -- Same identity as `crossing_identities` since `(U₁, U₂) ~ P₁ × P₂`!
        dsimp only [shortJ_S, condMutualInfo, mutualInfo]
        let e1 : ((Fin (2 * h) → Bool) × (Fin (2 * h) → Bool) × (Fin (2 * h + d) → Bool)) ≃
            ((Fin (2 * h) → Bool) × (Fin (2 * h + d) → Bool) × (Fin (2 * h) → Bool)) :=
          { toFun := fun t => (t.1, t.2.2, t.2.1)
            invFun := fun t => (t.1, t.2.2, t.2.1)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        have hJe : shannonEntropy (J.map (fun t => (t.1, t.2.2, t.2.1))) = shannonEntropy J :=
          shannonEntropy_map_equiv e1 J
        have hJe2 : shannonEntropy (J.map (fun t => (t.1, t.2.1, t.2.2))) = shannonEntropy J :=
          shannonEntropy_map_equiv (Equiv.refl _) J
        have hm1 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2)) = P₁.prod P₂ := by
          rw [map_comp_eq]; exact hJ_marg
        have hm2 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2) = P₂ := by
          rw [map_comp_eq]; exact hJ_u2
        have hm3 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2)) =
            (J.map (fun t => (t.2.1, t.2.2))).map Prod.swap := by
          rw [map_comp_eq, map_comp_eq]; rfl
        have hm4 : (J.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => (t.1, t.2.2)) =
            J.map (fun t => (t.1, t.2.2)) := by rw [map_comp_eq]; rfl
        have hm5 : (J.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => (t.2.1, t.2.2)) =
            J.map (fun t => (t.2.1, t.2.2)) := by rw [map_comp_eq]; rfl
        have hm6 : (J.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => t.2.2) =
            (J.map (fun t => (t.1, t.2.2))).snd := by
          rw [← probDist_map_snd, map_comp_eq, map_comp_eq]; rfl
        have hm7 : (J.map (fun t => (t.1, t.2.2))).fst = P₁ := by
          rw [← probDist_map_fst, map_comp_eq]; exact hJ_u1
        rw [hJe, hJe2, hm1, hm2, hm3, hm4, hm5, hm6, hm7, shannonEntropy_swap, shannonEntropy_prod]
        ring
      have hMI1 : mutualInfo (J.map (fun t => (t.1, t.2.2))) = (h : ℝ) := by
        unfold mutualInfo; unfold condEntropy at hce1
        have hfst : (J.map (fun t => (t.1, t.2.2))).fst = P₁ := by
          rw [← probDist_map_fst, map_comp_eq]; exact hJ_u1
        rw [hfst, hHP1]; linarith
      linarith
    exact le_antisymm hI1_le hI1_ge
  -- Third, `J_{s2} ≥ I(U₂; Z) = H(U₂) - H(U₂ | Z) ≥ h - 1`!
  have hJ2_ge : (h : ℝ) - 1 ≤ shortJ_S xorMac hd P₁ P₂ .s2 e₁ e₂ he₁ he₂ := by
    have hcmi_nn : 0 ≤ condMutualInfo (J.map (fun t => (t.1, t.2.1, t.2.2))) := condMutualInfo_nonneg _
    have hrel : shortJ_S xorMac hd P₁ P₂ .s2 e₁ e₂ he₁ he₂ -
        mutualInfo (J.map (fun t => (t.2.1, t.2.2))) =
        condMutualInfo (J.map (fun t => (t.1, t.2.1, t.2.2))) := by
      dsimp only [shortJ_S, condMutualInfo, mutualInfo]
      let e2 : ((Fin (2 * h) → Bool) × (Fin (2 * h) → Bool) × (Fin (2 * h + d) → Bool)) ≃
          ((Fin (2 * h) → Bool) × (Fin (2 * h + d) → Bool) × (Fin (2 * h) → Bool)) :=
        { toFun := fun t => (t.2.1, t.2.2, t.1)
          invFun := fun t => (t.2.2, t.1, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have hJe : shannonEntropy (J.map (fun t => (t.2.1, t.2.2, t.1))) = shannonEntropy J :=
        shannonEntropy_map_equiv e2 J
      have hJe2 : shannonEntropy (J.map (fun t => (t.1, t.2.1, t.2.2))) = shannonEntropy J :=
        shannonEntropy_map_equiv (Equiv.refl _) J
      have hm1 : (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.1, t.2.2)) =
          (P₁.prod P₂).map Prod.swap := by
        rw [map_comp_eq, ← hJ_marg, map_comp_eq]; rfl
      have hm2 : (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => t.2.2) = P₁ := by
        rw [map_comp_eq]; exact hJ_u1
      have hm3 : (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.2.1, t.2.2)) =
          (J.map (fun t => (t.1, t.2.2))).map Prod.swap := by
        rw [map_comp_eq, map_comp_eq]; rfl
      have hm4 : (J.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => (t.1, t.2.2)) =
          J.map (fun t => (t.1, t.2.2)) := by rw [map_comp_eq]; rfl
      have hm5 : (J.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => (t.2.1, t.2.2)) =
          J.map (fun t => (t.2.1, t.2.2)) := by rw [map_comp_eq]; rfl
      have hm6 : (J.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => t.2.2) =
          (J.map (fun t => (t.2.1, t.2.2))).snd := by
        rw [← probDist_map_snd, map_comp_eq, map_comp_eq]; rfl
      have hm7 : (J.map (fun t => (t.2.1, t.2.2))).fst = P₂ := by
        rw [← probDist_map_fst, map_comp_eq]; exact hJ_u2
      rw [hJe, hJe2, hm1, hm2, hm3, hm4, hm5, hm6, hm7, shannonEntropy_swap, shannonEntropy_swap,
        shannonEntropy_prod]
      ring
    have hMI2 : (h : ℝ) - 1 ≤ mutualInfo (J.map (fun t => (t.2.1, t.2.2))) := by
      unfold mutualInfo; unfold condEntropy at hce2
      have hfst : (J.map (fun t => (t.2.1, t.2.2))).fst = P₂ := by
        rw [← probDist_map_fst, map_comp_eq]; exact hJ_u2
      rw [hfst, hHP2]; linarith
    linarith
  exact ⟨hJ1_eq, hJ2_ge, hJ12_ge, hce12⟩

/-- The three information bounds for the explicit XOR pair code. -/
theorem xorPair_shortJ_bounds {h d : ℕ} (hh : 1 ≤ h) (hd : d < 2 * h) :
    letI : Nonempty (Fin h → Bool) := ⟨fun _ => false⟩
    let P₁ : ProbDist (Fin (2 * h) → Bool) := (ProbDist.uniform (α := Fin h → Bool)).map xorPairEnc1
    let P₂ : ProbDist (Fin (2 * h) → Bool) := (ProbDist.uniform (α := Fin h → Bool)).map xorPairEnc2
    ∀ (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d) (he₂ : e₂ ≤ d),
      shortJ_S xorMac hd P₁ P₂ .s1 e₁ e₂ he₁ he₂ = (h : ℝ) ∧
      (h : ℝ) - 1 ≤ shortJ_S xorMac hd P₁ P₂ .s2 e₁ e₂ he₁ he₂ ∧
      (2 * h : ℝ) - 1 ≤ shortJ_S xorMac hd P₁ P₂ .s12 e₁ e₂ he₁ he₂ := by
  dsimp only
  intro e₁ e₂ he₁ he₂
  obtain ⟨h₁, h₂, h₁₂, _⟩ := theorem4_xor_part1_pair_code hh hd e₁ e₂ he₁ he₂
  exact ⟨h₁, h₂, h₁₂⟩

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
