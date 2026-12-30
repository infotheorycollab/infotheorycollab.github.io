import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ForneyAchievabilityOperational
import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.Transfer

/-! Transfer erasure codes on a super-letter channel to every sufficiently
long physical blocklength. -/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open Problems.ZeroUndetectedErrorCapacity
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (blockEquiv blockSplit blocks)
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem block_trans_factor (W : DMC X Y) {q L r : ℕ}
    (x : Fin q → Fin L → X) (fill : X)
    (ys : (Fin q → Fin L → Y) × (Fin r → Y)) :
    (W.power (q * L + r)).trans (blockSplit q L r (x, fun _ => fill)) (blockSplit q L r ys) =
      ((W.power L).power q).trans x ys.1 * (W.power r).trans (fun _ => fill) ys.2 := by
  simp only [DMC.power]
  rw [← (blockEquiv q L r).prod_comp]
  simp only [Fintype.prod_sum_type, blockSplit, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type]

private theorem pad_erasure_code (W : DMC X Y) {q L r M : ℕ} (fill : X)
    (enc : Fin M → Fin q → Fin L → X) (dec : (Fin q → Fin L → Y) → Option (Fin M))
    (hZ : IsZeroUndetectedErrorCode (W.power L) q M enc dec) :
    let paddedEnc := fun m => blockSplit q L r (enc m, fun _ => fill)
    let paddedDec := fun y : Fin (q * L + r) → Y => dec (blocks y)
    IsZeroUndetectedErrorCode W (q * L + r) M paddedEnc paddedDec ∧
      ∀ m, zueMsgError W (q * L + r) M paddedEnc paddedDec m =
        zueMsgError (W.power L) q M enc dec m := by
  have hblocks (ys : (Fin q → Fin L → Y) × (Fin r → Y)) :
      blocks (blockSplit q L r ys) = ys.1 := by
    funext i j
    simp [blocks, blockSplit]
  dsimp only
  constructor
  · intro m m' y hne hdec
    obtain ⟨ys, rfl⟩ := (blockSplit q L r).surjective y
    change dec (blocks (blockSplit q L r ys)) = some m' at hdec
    rw [hblocks] at hdec
    rw [block_trans_factor, hZ m m' ys.1 hne hdec, zero_mul]
  · intro m
    unfold zueMsgError
    rw [← (blockSplit q L r).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hblocks, block_trans_factor]
    split_ifs
    · rw [← Finset.mul_sum, (W.power r).sum_one (fun _ => fill), mul_one]
    · simp

private theorem uniqueness_decoder_improves (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M))
    (hZ : IsZeroUndetectedErrorCode W n M enc dec) (m : Fin M) :
    zueMsgError W n M enc (uniqueSupportDecoder W enc) m ≤ zueMsgError W n M enc dec m := by
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hdec : dec y = some m
  · by_cases hpos : 0 < (W.power n).trans (enc m) y
    · have hgood := (uniqueSupportDecoder_spec W enc y m).mpr
        ⟨hpos, fun j hj => by
          by_contra hne
          exact (ne_of_gt hj) (hZ j m y hne hdec)⟩
      simp [hgood, hdec]
    · simp [hdec, le_antisymm (le_of_not_gt hpos) ((W.power n).nonneg _ _)]
  · rw [if_pos hdec]
    split_ifs <;> first | exact le_rfl | exact (W.power n).nonneg _ _

/-- A rate below the scaled super-letter rate is achievable at every
sufficiently large physical blocklength. -/
theorem isZueAchievable_of_block [Nonempty X] (W : DMC X Y) {L : ℕ} (hL : 0 < L)
    {R S : ℝ} (hR : 0 ≤ R) (hRS : R * L < S) (h : IsZueAchievable (W.power L) S) :
    IsZueAchievable W R := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hGap : 0 < S - R * L := sub_pos.mpr hRS
  refine ⟨hR, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.2 ε hε
  obtain ⟨N', hN'⟩ := exists_nat_gt (S * L / (S - R * L))
  refine ⟨(N + 1) * L + N', fun n hn => ?_⟩
  obtain ⟨q, r, hr, hnqr⟩ : ∃ q r, r < L ∧ n = q * L + r :=
    ⟨n / L, n % L, Nat.mod_lt n hL, (Nat.div_add_mod' n L).symm⟩
  have hnBlock : (n : ℝ) = (q : ℝ) * L + r := by exact_mod_cast hnqr
  have hrL : (r : ℝ) < L := by exact_mod_cast hr
  have hq : N ≤ q := by
    by_contra! hqN
    have hmul : (q + 1) * L ≤ (N + 1) * L + N' :=
      (Nat.mul_le_mul_right L ((Nat.succ_le_of_lt hqN).trans (Nat.le_succ N))).trans
        (Nat.le_add_right _ _)
    have hlt : n < (q + 1) * L := by rw [hnqr, Nat.add_mul, one_mul]; omega
    omega
  have hN'n : (N' : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left N' ((N + 1) * L)).trans hn
  have hExponent : (n : ℝ) * R ≤ (q : ℝ) * S := by
    have hlarge := (div_lt_iff₀ hGap).mp (hN'.trans_le hN'n)
    have htail := mul_le_mul_of_nonneg_right (show (n : ℝ) - L ≤ (q : ℝ) * L by linarith) h.1
    apply le_of_mul_le_mul_right _ hLr
    nlinarith only [hlarge, htail]
  let K := max 1 ⌊(2 : ℝ)^((n : ℝ) * R)⌋₊
  let M := max 1 ⌊(2 : ℝ)^((q : ℝ) * S)⌋₊
  have hSize : K ≤ M :=
    max_le_max le_rfl (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExponent))
  obtain ⟨enc, dec, hZ, hErr⟩ := hN q hq
  let e : Fin K ↪ Fin M := Fin.castLEEmb hSize
  let smallEnc := enc ∘ e
  let smallDec := uniqueSupportDecoder (W.power L) smallEnc
  have hSmall (m : Fin K) : zueMsgError (W.power L) q K smallEnc smallDec m ≤ ε :=
    (zueMsgError_restrict_le (W.power L) e enc m).trans
      ((uniqueness_decoder_improves (W.power L) enc dec hZ (e m)).trans (hErr (e m)))
  let fill : X := Classical.choice inferInstance
  have hPad := pad_erasure_code (r := r) W fill smallEnc smallDec
    (uniqueSupportDecoder_isZue (W.power L) smallEnc)
  subst n
  exact ⟨_, _, hPad.1, fun m => (hPad.2 m).trans_le (hSmall m)⟩

/-- The uniform-input multi-letter Forney lower bound for the physical channel. -/
theorem forneyMultiletterLowerBound : ForneyMultiletterLowerBound := by
  intro X Y _ _ W L hL S hS
  haveI : Nonempty X := ⟨hS.choose ⟨0, hL⟩⟩
  have hLr : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  by_contra! h
  obtain ⟨R, hCap, hForney⟩ := exists_between h
  have hNonneg :=
    InfoTheory.Known.Certificates.ZeroUndetectedErrorCapacity.zeroUndetectedErrorCapacity_nonneg W
  have hR : 0 ≤ R := hNonneg.trans hCap.le
  have hScaled := (lt_div_iff₀ hLr).mp hForney
  obtain ⟨T, hRT, hT⟩ := exists_between hScaled
  have hTA : IsZueAchievable (W.power L) T := by
    refine isZueAchievable_lt_forneyRate (W.power L) (forneyUniformOn S hS)
      ((mul_nonneg hR hLr.le).trans hRT.le) ?_
    rwa [forneyRate_uniformOn]
  have hBdd : BddAbove {t : ℝ | IsZueAchievable W t} :=
    ⟨Real.logb 2 (Fintype.card X : ℝ), fun _ ht =>
      InfoTheory.Known.Certificates.ZeroUndetectedErrorCapacity.rate_le_log_card_of_isZueAchievable W ht⟩
  exact (not_le_of_gt hCap) (le_csSup hBdd (isZueAchievable_of_block W hL hR hRT hTA))

run_cmd do
  for name in [``isZueAchievable_of_block, ``forneyMultiletterLowerBound] do
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
