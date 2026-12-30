import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.SCModel

/-!
# Genie-aided bit errors over a general finite BMS channel

* Translating the message by a word `v` and the observation by the encoded
  word preserves the synthetic SC likelihood (output symmetry and linearity).
* Hence, for a standard (context-independent) tie rule, the genie-aided error
  at an information index does not depend on the frozen bits, and equals the
  uniform-input error.
* For every SC decision (even with arbitrary ties), the uniform-input error
  is the sum of the smaller likelihood in each observation/prefix cell.
* The block error dominates the genie-aided error at every information index.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

open InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent

variable {ℓ m : ℕ}

/-- Relabel each output by the encoded shift. -/
def shiftOutput (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS) (v : PolarWord ℓ m)
    (y : ChannelOutput W ℓ m) : ChannelOutput W ℓ m :=
  fun j => W.shift (polarEncode ℓ m G v j) (y j)

theorem shiftOutput_involutive (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (v : PolarWord ℓ m) : Function.Involutive (shiftOutput G W v) := by
  intro y
  funext j
  exact W.shift_involutive _ (y j)

theorem polarWeight_shift (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (u v : PolarWord ℓ m) (y : ChannelOutput W ℓ m) :
    polarWeight G W (u + v) (shiftOutput G W v y) = polarWeight G W u y := by
  unfold polarWeight shiftOutput
  rw [polarEncode_add]
  exact Finset.prod_congr rfl fun j _ => W.trans_shift _ _ _

theorem polarPrefix_add (hℓ : 0 < ℓ) (t : Fin (ℓ ^ m)) (u v : PolarWord ℓ m) :
    polarPrefix hℓ t (u + v) = polarPrefix hℓ t u + polarPrefix hℓ t v := rfl

/-- Translation equivariance of the synthetic likelihood. -/
theorem tensorLikelihood_translate (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (t : Fin (ℓ ^ m)) (y : ChannelOutput W ℓ m)
    (pre : Fin t.val → ZMod 2) (b : ZMod 2) (v : PolarWord ℓ m) :
    tensorLikelihood hℓ G W t (shiftOutput G W v y) (pre + polarPrefix hℓ t v)
        (b + v (polarIdx ℓ m hℓ t)) = tensorLikelihood hℓ G W t y pre b := by
  classical
  unfold tensorLikelihood
  rw [← Equiv.sum_comp (Equiv.addRight v)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_addRight]
  have hc : (polarPrefix hℓ t (u + v) = pre + polarPrefix hℓ t v ∧
      (u + v) (polarIdx ℓ m hℓ t) = b + v (polarIdx ℓ m hℓ t)) ↔
      (polarPrefix hℓ t u = pre ∧ u (polarIdx ℓ m hℓ t) = b) := by
    rw [polarPrefix_add]
    simp only [Pi.add_apply, add_left_inj]
  have hw := polarWeight_shift G W u v y
  unfold polarWeight at hw
  simp only [hc]
  split_ifs
  · exact hw
  · rfl

/-- A shift that vanishes at the current index preserves a standard decision. -/
theorem standardDecoder_translate (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (τ : Fin (ℓ ^ m) → ZMod 2) (t : Fin (ℓ ^ m))
    (y : ChannelOutput W ℓ m) (pre : Fin t.val → ZMod 2) (v : PolarWord ℓ m)
    (hv : v (polarIdx ℓ m hℓ t) = 0) :
    standardDecoder hℓ G W τ t (shiftOutput G W v y) (pre + polarPrefix hℓ t v) =
      standardDecoder hℓ G W τ t y pre := by
  have h0 := tensorLikelihood_translate hℓ G W t y pre 0 v
  have h1 := tensorLikelihood_translate hℓ G W t y pre 1 v
  rw [hv, add_zero] at h0 h1
  unfold standardDecoder
  rw [h0, h1]

open Classical in
/-- Genie-aided error at index `t` for a given message word. -/
noncomputable def bitErrorGiven (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (dec : Decoder W ℓ m) (t : Fin (ℓ ^ m)) (u : PolarWord ℓ m) : ℝ :=
  ∑ y : ChannelOutput W ℓ m,
    if dec t y (polarPrefix hℓ t u) ≠ u (polarIdx ℓ m hℓ t) then polarWeight G W u y else 0

theorem bitErrorGiven_nonneg (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (dec : Decoder W ℓ m) (t : Fin (ℓ ^ m)) (u : PolarWord ℓ m) :
    0 ≤ bitErrorGiven hℓ G W dec t u := by
  classical
  unfold bitErrorGiven
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact polarWeight_nonneg G W u y
  · exact le_rfl

/-- With a standard tie rule, the genie error depends only on the current bit. -/
theorem bitErrorGiven_eq_of_bit_eq (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (τ : Fin (ℓ ^ m) → ZMod 2) (t : Fin (ℓ ^ m)) (u v : PolarWord ℓ m)
    (h : u (polarIdx ℓ m hℓ t) = v (polarIdx ℓ m hℓ t)) :
    bitErrorGiven hℓ G W (standardDecoder hℓ G W τ) t u =
      bitErrorGiven hℓ G W (standardDecoder hℓ G W τ) t v := by
  classical
  let s := v - u
  have hs : s (polarIdx ℓ m hℓ t) = 0 := by simp [s, h]
  have huv : u + s = v := by dsimp [s]; abel
  let e : ChannelOutput W ℓ m ≃ ChannelOutput W ℓ m :=
    ⟨shiftOutput G W s, shiftOutput G W s,
      shiftOutput_involutive G W s, shiftOutput_involutive G W s⟩
  unfold bitErrorGiven
  conv_rhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hd := standardDecoder_translate hℓ G W τ t y (polarPrefix hℓ t u) s hs
  rw [← polarPrefix_add, huv] at hd
  change standardDecoder hℓ G W τ t (e y) (polarPrefix hℓ t v) = _ at hd
  have hw : polarWeight G W v (e y) = polarWeight G W u y := by
    rw [← huv]
    exact polarWeight_shift G W u s y
  change _ = if standardDecoder hℓ G W τ t (e y) (polarPrefix hℓ t v) ≠ v (polarIdx ℓ m hℓ t)
    then polarWeight G W v (e y) else 0
  rw [hd, hw, h]

/-- The genie-aided bit error under a uniform message on all `ℓ^m` bits. -/
noncomputable def uniformBitError (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (dec : Decoder W ℓ m) (t : Fin (ℓ ^ m)) : ℝ :=
  (1 / (Fintype.card (PolarWord ℓ m) : ℝ)) * ∑ u, bitErrorGiven hℓ G W dec t u

/-- For standard ties, the frozen-averaged genie error at an information index
equals the uniform-message genie error. -/
theorem bitError_average_eq_uniform (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (τ : Fin (ℓ ^ m) → ZMod 2) (A : Finset (Fin m → Fin ℓ))
    (t : Fin (ℓ ^ m)) (ht : polarIdx ℓ m hℓ t ∈ A) :
    (1 / ((2 ^ A.card : ℕ) : ℝ)) *
      (∑ u ∈ codeWords A, bitErrorGiven hℓ G W (standardDecoder hℓ G W τ) t u) =
        uniformBitError hℓ G W (standardDecoder hℓ G W τ) t := by
  classical
  let i := polarIdx ℓ m hℓ t
  let f (x : ZMod 2) := bitErrorGiven hℓ G W (standardDecoder hℓ G W τ) t (fun _ => x)
  have hgiven (u : PolarWord ℓ m) :
      bitErrorGiven hℓ G W (standardDecoder hℓ G W τ) t u = f (u i) :=
    bitErrorGiven_eq_of_bit_eq hℓ G W τ t u _ rfl
  simp_rw [uniformBitError, hgiven]
  rw [codeWords_average_coord A ht]
  have hfull := codeWords_average_coord (Finset.univ : Finset (Fin m → Fin ℓ))
    (Finset.mem_univ i) f
  have heq : codeWords (Finset.univ : Finset (Fin m → Fin ℓ)) = Finset.univ := by
    ext u
    simp
  rw [heq, Finset.card_univ] at hfull
  simpa [Fintype.card_pi, ZMod.card] using hfull.symm

theorem likelihood_weighted_sum (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (t : Fin (ℓ ^ m)) (y : ChannelOutput W ℓ m)
    (f : (Fin t.val → ZMod 2) × ZMod 2 → ℝ) :
    (∑ a, tensorLikelihood hℓ G W t y a.1 a.2 * f a) =
      ∑ u, polarWeight G W u y * f (polarPrefix hℓ t u, u (polarIdx ℓ m hℓ t)) := by
  classical
  let out (u : PolarWord ℓ m) := (polarPrefix hℓ t u, u (polarIdx ℓ m hℓ t))
  have hrow (a : (Fin t.val → ZMod 2) × ZMod 2) :
      tensorLikelihood hℓ G W t y a.1 a.2 =
        ∑ u, if out u = a then polarWeight G W u y else 0 := by
    unfold tensorLikelihood
    refine Finset.sum_congr rfl fun u _ => ?_
    have heq : out u = a ↔ polarPrefix hℓ t u = a.1 ∧ u (polarIdx ℓ m hℓ t) = a.2 :=
      Prod.ext_iff
    by_cases he : out u = a
    · rw [ite_eq_left (heq.mp he), ite_eq_left he]; rfl
    · rw [ite_eq_right (mt heq.mpr he), ite_eq_right he]
  simp_rw [hrow, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rfl

/-- For any SC decision rule (ties arbitrary), the uniform-message genie error
is the sum, over observation/prefix cells, of the smaller likelihood. -/
theorem uniformBitError_eq_min (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (dec : Decoder W ℓ m) (hdec : IsSCDecision hℓ G W dec)
    (t : Fin (ℓ ^ m)) :
    uniformBitError hℓ G W dec t =
      (1 / (Fintype.card (PolarWord ℓ m) : ℝ)) *
        ∑ y : ChannelOutput W ℓ m, ∑ pre : Fin t.val → ZMod 2,
          min (tensorLikelihood hℓ G W t y pre 0) (tensorLikelihood hℓ G W t y pre 1) := by
  classical
  unfold uniformBitError bitErrorGiven
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  let f (a : (Fin t.val → ZMod 2) × ZMod 2) : ℝ := if dec t y a.1 ≠ a.2 then 1 else 0
  have h := likelihood_weighted_sum hℓ G W t y f
  simp only [f, mul_ite, mul_one, mul_zero] at h
  rw [← h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pre _ => ?_
  rw [zmodTwo_sum]
  obtain ⟨h₀, h₁⟩ := hdec t y pre
  rcases lt_trichotomy (tensorLikelihood hℓ G W t y pre 0)
      (tensorLikelihood hℓ G W t y pre 1) with hl | hl | hl
  · simp [h₁ hl, min_eq_left hl.le]
  · rcases zmodTwo_eq_zero_or_one (dec t y pre) with hd | hd <;> simp [hd, hl]
  · simp [h₀ hl, min_eq_right hl.le]

/-- The block error dominates the genie error at every information index,
for a standard SC decision. -/
theorem uniformBitError_le_blockError (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (A : Finset (Fin m → Fin ℓ)) (dec : Decoder W ℓ m)
    (hdec : IsStandardSC hℓ G W dec) (t : Fin (ℓ ^ m)) (ht : polarIdx ℓ m hℓ t ∈ A) :
    uniformBitError hℓ G W dec t ≤ blockError hℓ G A W dec := by
  classical
  obtain ⟨τ, rfl⟩ := hdec.eq_rule
  rw [← bitError_average_eq_uniform hℓ G W τ A t ht]
  unfold blockError bitErrorGiven
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun y _ => ?_) (by positivity)
  by_cases he : standardDecoder hℓ G W τ t y (polarPrefix hℓ t u) ≠ u (polarIdx ℓ m hℓ t)
  · rw [ite_eq_left he, ite_eq_left ⟨t, ht, he⟩]
  · rw [ite_eq_right he]
    split_ifs
    · exact polarWeight_nonneg G W u y
    · exact le_rfl

end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
