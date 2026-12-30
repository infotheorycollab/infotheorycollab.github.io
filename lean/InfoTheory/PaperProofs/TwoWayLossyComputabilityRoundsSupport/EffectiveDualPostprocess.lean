import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDualGrid
import Mathlib.Data.List.ProdSigma

/-!
# Exact rational output reduction for the dual grid

The input is the list of penalty points and the corresponding rational LP answers.
The transcript accounts for the arithmetic of the final maximum, separately from
constructing the list and solving the linear programs.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset

/-- A binary rational operation in the final dual-grid reduction. -/
inductive RationalPostOperation
  | add
  | sub
  | mul
  | maximum

/-- The two operands of one executed rational operation. -/
structure RationalPostStep where
  operation : RationalPostOperation
  lhs : ℚ
  rhs : ℚ

namespace RationalPostStep

def value (s : RationalPostStep) : ℚ :=
  match s.operation with
  | .add => s.lhs + s.rhs
  | .sub => s.lhs - s.rhs
  | .mul => s.lhs * s.rhs
  | .maximum => max s.lhs s.rhs

def heightBound (s : RationalPostStep) (B : ℕ) : Prop :=
  BernsteinRatHeight s.lhs B ∧ BernsteinRatHeight s.rhs B ∧ BernsteinRatHeight s.value B

/-- Charge a polynomial binary-operation bound at the actual largest operand width.
The prefactor and degree describe the chosen implementation of exact rational arithmetic. -/
def bitCharge (prefactor degree : ℕ) (s : RationalPostStep) : ℕ :=
  prefactor * (max (bernsteinRatBitLength s.lhs) (bernsteinRatBitLength s.rhs) + 1) ^ degree

end RationalPostStep

/-- A value with its arithmetic transcript in reverse execution order. -/
structure RationalPostResult where
  value : ℚ
  steps : List RationalPostStep

/-- One penalty point and its already-computed rational LP value. -/
abbrev RationalDualReply := (ℚ × ℚ) × ℚ

/-- The six arithmetic operations giving one dual-grid objective estimate. -/
def rationalDualCandidate (K CP : ℚ) (D : ℚ × ℚ) (reply : RationalDualReply) :
    RationalPostResult :=
  let scaled : RationalPostStep := ⟨.mul, K, reply.2⟩
  let reward : RationalPostStep := ⟨.sub, CP, scaled.value⟩
  let axis₁ : RationalPostStep := ⟨.mul, reply.1.1, D.1⟩
  let axis₂ : RationalPostStep := ⟨.mul, reply.1.2, D.2⟩
  let penalty : RationalPostStep := ⟨.add, axis₁.value, axis₂.value⟩
  let score : RationalPostStep := ⟨.sub, reward.value, penalty.value⟩
  ⟨score.value, [score, penalty, axis₂, axis₁, reward, scaled]⟩

theorem rationalDualCandidate_value (K CP : ℚ) (D : ℚ × ℚ) (reply : RationalDualReply) :
    (rationalDualCandidate K CP D reply).value =
      CP - K * reply.2 - (reply.1.1 * D.1 + reply.1.2 * D.2) := rfl

/-- Continue scanning the list of solver replies. Each candidate adds its six
arithmetic steps, then one exact comparison for the running maximum. -/
def rationalDualOutputFold (K CP : ℚ) (D : ℚ × ℚ) :
    List RationalDualReply → RationalPostResult → RationalPostResult
  | [], result => result
  | reply :: rest, result =>
    let candidate := rationalDualCandidate K CP D reply
    let step : RationalPostStep := ⟨.maximum, result.value, candidate.value⟩
    rationalDualOutputFold K CP D rest ⟨step.value, step :: (candidate.steps ++ result.steps)⟩

theorem rationalDualOutputFold_value_le_iff (K CP : ℚ) (D : ℚ × ℚ)
    (replies : List RationalDualReply) (initial : RationalPostResult) (a : ℚ) :
    (rationalDualOutputFold K CP D replies initial).value ≤ a ↔
      initial.value ≤ a ∧ ∀ reply ∈ replies, (rationalDualCandidate K CP D reply).value ≤ a := by
  induction replies generalizing initial with
  | nil => simp [rationalDualOutputFold]
  | cons reply rest ih =>
    simp only [rationalDualOutputFold, ih, RationalPostStep.value, max_le_iff,
      List.forall_mem_cons, and_assoc]

private theorem rationalDualCandidate_height {K CP : ℚ} {D : ℚ × ℚ}
    {reply : RationalDualReply} {B : ℕ}
    (hK : BernsteinRatHeight K B) (hCP : BernsteinRatHeight CP B)
    (hD1 : BernsteinRatHeight D.1 B) (hD2 : BernsteinRatHeight D.2 B)
    (hl1 : BernsteinRatHeight reply.1.1 B) (hl2 : BernsteinRatHeight reply.1.2 B)
    (hopt : BernsteinRatHeight reply.2 B) :
    BernsteinRatHeight (rationalDualCandidate K CP D reply).value (7 * B + 3) ∧
      ∀ s ∈ (rationalDualCandidate K CP D reply).steps, s.heightBound (7 * B + 3) := by
  let scaled : RationalPostStep := ⟨.mul, K, reply.2⟩
  let reward : RationalPostStep := ⟨.sub, CP, scaled.value⟩
  let axis₁ : RationalPostStep := ⟨.mul, reply.1.1, D.1⟩
  let axis₂ : RationalPostStep := ⟨.mul, reply.1.2, D.2⟩
  let penalty : RationalPostStep := ⟨.add, axis₁.value, axis₂.value⟩
  let score : RationalPostStep := ⟨.sub, reward.value, penalty.value⟩
  have hscaled : BernsteinRatHeight scaled.value (2 * B) := by
    simpa only [scaled, RationalPostStep.value, two_mul] using hK.mul hopt
  have hreward : BernsteinRatHeight reward.value (3 * B + 1) := by
    change BernsteinRatHeight (CP - scaled.value) _
    exact (hCP.sub hscaled).mono (by omega)
  have haxis₁ : BernsteinRatHeight axis₁.value (2 * B) := by
    simpa only [axis₁, RationalPostStep.value, two_mul] using hl1.mul hD1
  have haxis₂ : BernsteinRatHeight axis₂.value (2 * B) := by
    simpa only [axis₂, RationalPostStep.value, two_mul] using hl2.mul hD2
  have hpenalty : BernsteinRatHeight penalty.value (4 * B + 1) := by
    change BernsteinRatHeight (axis₁.value + axis₂.value) _
    exact (haxis₁.add haxis₂).mono (by omega)
  have hscore : BernsteinRatHeight score.value (7 * B + 3) := by
    change BernsteinRatHeight (reward.value - penalty.value) _
    exact (hreward.sub hpenalty).mono (by omega)
  refine ⟨hscore, ?_⟩
  intro s hs
  change s ∈ [score, penalty, axis₂, axis₁, reward, scaled] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hreward.mono (by omega), hpenalty.mono (by omega), hscore⟩
  · exact ⟨haxis₁.mono (by omega), haxis₂.mono (by omega), hpenalty.mono (by omega)⟩
  · exact ⟨hl2.mono (by omega), hD2.mono (by omega), haxis₂.mono (by omega)⟩
  · exact ⟨hl1.mono (by omega), hD1.mono (by omega), haxis₁.mono (by omega)⟩
  · exact ⟨hCP.mono (by omega), hscaled.mono (by omega), hreward.mono (by omega)⟩
  · exact ⟨hK.mono (by omega), hopt.mono (by omega), hscaled.mono (by omega)⟩

private theorem rationalDualOutputFold_height {K CP : ℚ} {D : ℚ × ℚ}
    (replies : List RationalDualReply) (initial : RationalPostResult) {B : ℕ}
    (hK : BernsteinRatHeight K B) (hCP : BernsteinRatHeight CP B)
    (hD1 : BernsteinRatHeight D.1 B) (hD2 : BernsteinRatHeight D.2 B)
    (hReply : ∀ r ∈ replies, BernsteinRatHeight r.1.1 B ∧
      BernsteinRatHeight r.1.2 B ∧ BernsteinRatHeight r.2 B)
    (hInit : BernsteinRatHeight initial.value (7 * B + 3))
    (hTrace : ∀ s ∈ initial.steps, s.heightBound (7 * B + 3)) :
    BernsteinRatHeight (rationalDualOutputFold K CP D replies initial).value (7 * B + 3) ∧
      ∀ s ∈ (rationalDualOutputFold K CP D replies initial).steps, s.heightBound (7 * B + 3) := by
  induction replies generalizing initial with
  | nil => exact ⟨hInit, hTrace⟩
  | cons reply rest ih =>
    let cand := rationalDualCandidate K CP D reply
    let step : RationalPostStep := ⟨.maximum, initial.value, cand.value⟩
    obtain ⟨hLambda1, hLambda2, hout⟩ := hReply reply (by simp)
    obtain ⟨hc, hcs⟩ := rationalDualCandidate_height (reply := reply) hK hCP hD1 hD2 hLambda1 hLambda2 hout
    have hmax : BernsteinRatHeight step.value (7 * B + 3) := by
      change BernsteinRatHeight (max initial.value cand.value) _
      rcases le_total initial.value cand.value with h | h
      · simpa only [max_eq_right h] using hc
      · rwa [max_eq_left h]
    change BernsteinRatHeight
        (rationalDualOutputFold K CP D rest ⟨step.value, step :: (cand.steps ++ initial.steps)⟩).value _ ∧ _
    refine ih _ (fun r hr => hReply r (List.mem_cons_of_mem _ hr)) hmax ?_
    intro s hs
    simp only [List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact ⟨hInit, hc, hmax⟩
    · exact hcs s hs
    · exact hTrace s hs

theorem rationalDualOutputFold_steps (K CP : ℚ) (D : ℚ × ℚ)
    (replies : List RationalDualReply) (initial : RationalPostResult) :
    (rationalDualOutputFold K CP D replies initial).steps.length = initial.steps.length + 7 * replies.length := by
  induction replies generalizing initial with
  | nil => simp [rationalDualOutputFold]
  | cons reply rest ih =>
    simp only [rationalDualOutputFold, ih, List.length_cons, List.length_append, List.length_nil,
      rationalDualCandidate]
    omega

/-- Enumerate one axis by its integer indices before taking the product.
This avoids any noncomputable choice of a list representing a finite set. -/
def rationalDualAxisPoints (M0 D' Dmax γ : ℚ) : List ℚ :=
  (List.range (rationalDualSubdivisions M0 D' Dmax γ + 1)).map
    (rationalDualPoint M0 D' Dmax γ)

private theorem rationalDualAxisPoints_mem {M0 D' Dmax γ x : ℚ} :
    x ∈ rationalDualAxisPoints M0 D' Dmax γ ↔ x ∈ rationalDualGrid M0 D' Dmax γ := by
  simp only [rationalDualAxisPoints, rationalDualGrid, List.mem_map, List.mem_range,
    Finset.mem_image, Finset.mem_range]

private theorem rationalDualGrid_card_eq {M0 D' Dmax γ : ℚ} (hM : 0 < M0) (hD' : 0 < D') :
    (rationalDualGrid M0 D' Dmax γ).card = rationalDualSubdivisions M0 D' Dmax γ + 1 := by
  have hn : 0 < rationalDualSubdivisions M0 D' Dmax γ := by
    unfold rationalDualSubdivisions
    exact Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hnq : 0 < (rationalDualSubdivisions M0 D' Dmax γ : ℚ) := by exact_mod_cast hn
  have hscale : (rationalDualSubdivisions M0 D' Dmax γ : ℚ)⁻¹ * (M0 / D') ≠ 0 :=
    mul_ne_zero (inv_ne_zero hnq.ne') (div_ne_zero hM.ne' hD'.ne')
  unfold rationalDualGrid
  rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro i j hij
  have h : (i : ℚ) = (j : ℚ) := mul_right_cancel₀ hscale
    (by simpa only [rationalDualPoint, div_eq_mul_inv, mul_assoc] using hij)
  exact_mod_cast h

/-- The solver replies in the order induced by the two integer index ranges. -/
def rationalDualReplyList (M0 Dmax γ : ℚ) (D : ℚ × ℚ) (optimum : ℚ × ℚ → ℚ) :
    List RationalDualReply :=
  (rationalDualAxisPoints M0 D.1 Dmax γ ×ˢ rationalDualAxisPoints M0 D.2 Dmax γ).map
    (fun g => (g, optimum g))

theorem rationalDualReplyList_mem {M0 Dmax γ : ℚ} {D : ℚ × ℚ}
    {optimum : ℚ × ℚ → ℚ} {r : RationalDualReply} :
    r ∈ rationalDualReplyList M0 Dmax γ D optimum ↔
      ∃ g ∈ rationalDualGrid M0 D.1 Dmax γ ×ˢ rationalDualGrid M0 D.2 Dmax γ,
        (g, optimum g) = r := by
  unfold rationalDualReplyList
  rw [List.mem_map]
  refine exists_congr fun g => ?_
  rcases g with ⟨a, b⟩
  rw [List.mem_product, Finset.mem_product, rationalDualAxisPoints_mem, rationalDualAxisPoints_mem]

theorem rationalDualReplyList_length {M0 Dmax γ : ℚ} {D : ℚ × ℚ}
    (hM : 0 < M0) (hD1 : 0 < D.1) (hD2 : 0 < D.2) (optimum : ℚ × ℚ → ℚ) :
    (rationalDualReplyList M0 Dmax γ D optimum).length =
      (rationalDualGrid M0 D.1 Dmax γ ×ˢ rationalDualGrid M0 D.2 Dmax γ).card := by
  rw [Finset.card_product, rationalDualGrid_card_eq hM hD1, rationalDualGrid_card_eq hM hD2]
  simp [rationalDualReplyList, rationalDualAxisPoints, List.length_product]

/-- Postprocess the solver's value at each point on the finite rational product grid.
The zero penalty supplies an initial candidate. The pointwise LP answers are provided. -/
def rationalDualPostprocess (K CP M0 Dmax γ : ℚ) (D : ℚ × ℚ)
    (optimum : ℚ × ℚ → ℚ) : RationalPostResult :=
  let initial := rationalDualCandidate K CP D ((0, 0), optimum (0, 0))
  rationalDualOutputFold K CP D (rationalDualReplyList M0 Dmax γ D optimum) initial

theorem rationalDualPostprocess_value (K CP M0 Dmax γ : ℚ) (D : ℚ × ℚ)
    (optimum : ℚ × ℚ → ℚ) :
    (rationalDualPostprocess K CP M0 Dmax γ D optimum).value =
      rationalDualEstimate K CP M0 Dmax γ D optimum := by
  let grid := rationalDualGrid M0 D.1 Dmax γ ×ˢ rationalDualGrid M0 D.2 Dmax γ
  let replies := rationalDualReplyList M0 Dmax γ D optimum
  let initial := rationalDualCandidate K CP D ((0, 0), optimum (0, 0))
  let score := fun g : ℚ × ℚ => CP - K * optimum g - (g.1 * D.1 + g.2 * D.2)
  have hzero : (0, 0) ∈ grid := Finset.mem_product.mpr
    ⟨rationalDualGrid_zero _ _ _ _, rationalDualGrid_zero _ _ _ _⟩
  change (rationalDualOutputFold K CP D replies initial).value = grid.sup' ⟨_, hzero⟩ score
  apply le_antisymm
  · rw [rationalDualOutputFold_value_le_iff]
    constructor
    · exact le_sup' (f := score) hzero
    · intro reply hreply
      obtain ⟨g, hg, rfl⟩ := rationalDualReplyList_mem.mp hreply
      exact le_sup' (f := score) hg
  · apply sup'_le
    intro g hg
    have hlo := (rationalDualOutputFold_value_le_iff K CP D replies initial _).mp le_rfl
    exact hlo.2 (g, optimum g) (rationalDualReplyList_mem.mpr ⟨g, hg, rfl⟩)

private theorem rationalPostSteps_bitCharge_le (prefactor degree B : ℕ)
    (steps : List RationalPostStep) (h : ∀ s ∈ steps, s.heightBound B) :
    (steps.map (RationalPostStep.bitCharge prefactor degree)).sum ≤
      steps.length * (prefactor * (4 * B + 8) ^ degree) := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    have hs := h s List.mem_cons_self
    have hr := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hwidth : max (bernsteinRatBitLength s.lhs) (bernsteinRatBitLength s.rhs) + 1 ≤ 4 * B + 8 :=
      Nat.add_le_add_right (max_le hs.1.bitLength_le hs.2.1.bitLength_le) 1
    have hcharge := Nat.mul_le_mul_left prefactor (Nat.pow_le_pow_left hwidth degree)
    change RationalPostStep.bitCharge prefactor degree s +
      (rest.map (RationalPostStep.bitCharge prefactor degree)).sum ≤
      (rest.length + 1) * (prefactor * (4 * B + 8) ^ degree)
    calc
      _ ≤ (prefactor * (4 * B + 8) ^ degree) +
          rest.length * (prefactor * (4 * B + 8) ^ degree) := Nat.add_le_add hcharge hr
      _ = _ := by simp [Nat.add_mul, Nat.add_comm]

/-- The exact final reduction has linear arithmetic-step count in the number of
solver replies. Heights cover the operands and result of every intermediate operation. -/
theorem rationalDualPostprocess_height_and_steps {K CP M0 Dmax γ : ℚ} {D : ℚ × ℚ}
    (optimum : ℚ × ℚ → ℚ) {B : ℕ}
    (hM : 0 < M0) (hD1_pos : 0 < D.1) (hD2_pos : 0 < D.2)
    (hK : BernsteinRatHeight K B) (hCP : BernsteinRatHeight CP B)
    (hD1 : BernsteinRatHeight D.1 B) (hD2 : BernsteinRatHeight D.2 B)
    (hReply : ∀ g ∈ rationalDualGrid M0 D.1 Dmax γ ×ˢ rationalDualGrid M0 D.2 Dmax γ,
      BernsteinRatHeight g.1 B ∧ BernsteinRatHeight g.2 B ∧ BernsteinRatHeight (optimum g) B) :
    let grid := rationalDualGrid M0 D.1 Dmax γ ×ˢ rationalDualGrid M0 D.2 Dmax γ
    let result := rationalDualPostprocess K CP M0 Dmax γ D optimum
    BernsteinRatHeight result.value (7 * B + 3) ∧
      (∀ s ∈ result.steps, s.heightBound (7 * B + 3)) ∧
      result.steps.length = 6 + 7 * grid.card ∧
      ∀ prefactor degree : ℕ,
        (result.steps.map (RationalPostStep.bitCharge prefactor degree)).sum ≤
          (6 + 7 * grid.card) * (prefactor * (4 * (7 * B + 3) + 8) ^ degree) := by
  let grid := rationalDualGrid M0 D.1 Dmax γ ×ˢ rationalDualGrid M0 D.2 Dmax γ
  let replies := rationalDualReplyList M0 Dmax γ D optimum
  let initial := rationalDualCandidate K CP D ((0, 0), optimum (0, 0))
  let result := rationalDualOutputFold K CP D replies initial
  have hzero : (0, 0) ∈ grid := Finset.mem_product.mpr
    ⟨rationalDualGrid_zero _ _ _ _, rationalDualGrid_zero _ _ _ _⟩
  obtain ⟨hl1, hl2, hout⟩ := hReply (0, 0) hzero
  obtain ⟨hi, his⟩ := rationalDualCandidate_height (reply := ((0, 0), optimum (0, 0))) hK hCP hD1 hD2 hl1 hl2 hout
  have hrep (r) (hr : r ∈ replies) :
      BernsteinRatHeight r.1.1 B ∧ BernsteinRatHeight r.1.2 B ∧ BernsteinRatHeight r.2 B := by
    obtain ⟨g, hg, rfl⟩ := rationalDualReplyList_mem.mp hr
    exact hReply g hg
  obtain ⟨hv, hs⟩ := rationalDualOutputFold_height replies initial hK hCP hD1 hD2 hrep hi his
  have hlen : result.steps.length = 6 + 7 * grid.card := by
    dsimp only [result]
    rw [rationalDualOutputFold_steps]
    rw [rationalDualReplyList_length hM hD1_pos hD2_pos]
    rfl
  refine ⟨hv, hs, hlen, fun prefactor degree => ?_⟩
  change (result.steps.map (RationalPostStep.bitCharge prefactor degree)).sum ≤ _
  simpa only [hlen] using rationalPostSteps_bitCharge_le prefactor degree (7 * B + 3) result.steps hs

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
