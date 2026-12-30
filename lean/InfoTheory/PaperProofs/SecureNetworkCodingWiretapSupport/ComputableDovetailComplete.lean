import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableDovetailSearch

/-!
# Soundness, Completeness, and Termination of the Computable Dovetailing Search

Completes the computable dovetailing engine for Theorem 3 `(4) ⇒ (3)`:
1. Base-`alpha` bijection `tupleEquiv` and rational PMF `ratProbDist` from integer `weights`.
2. `hApproxEntry_error`: exact error bound `≤ alpha^m / prec` between `hApproxEntry` and
   `subsetEntropyVec (ratProbDist ...)`, plus exact `0` at `∅`.
3. `intCentersAt_sound` and `intBoxesAt_complete` (using continuity of `negPLogP`).
4. `dovetailStep`, `computable_dovetailStep`, `dovetailStep_terminates` (by compactness of
   `[0, b]^{2^m - 1}` + `gridCoverTestQRep_iff`), and `kt102_dovetailCode` (total `Computable`
   via `Partrec.rfindOpt` + `Computable.of_eq_tot`).
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Known InfoTheory.Bridge CitedInputs

/-! ## 1. Base-`alpha` Tuple Bijection and Rational PMF `ratProbDist` -/

/-- Decode `x < alpha^m` into base-`alpha` digits `Fin m → Fin alpha`. -/
def decodeTuple (m alpha : ℕ) (hα : 1 ≤ alpha) (x : Fin (alpha ^ m)) : Fin m → Fin alpha :=
  fun i => ⟨(x.1 / alpha ^ i.1) % alpha, Nat.mod_lt _ hα⟩

/-- Encode base-`alpha` digits `f : Fin m → Fin alpha` into `< alpha^m`. -/
def encodeTuple (m alpha : ℕ) (f : Fin m → Fin alpha) : ℕ :=
  ∑ i : Fin m, (f i).1 * alpha ^ i.1

lemma encodeTuple_lt (m alpha : ℕ) (f : Fin m → Fin alpha) :
    encodeTuple m alpha f < alpha ^ m := by
  unfold encodeTuple
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, pow_succ']
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := ih (fun i => f i.castSucc)
    have hfl : (f (Fin.last k)).1 + 1 ≤ alpha := (f (Fin.last k)).2
    have hmul : ((f (Fin.last k)).1 + 1) * alpha ^ k ≤ alpha * alpha ^ k :=
      Nat.mul_le_mul_right _ hfl
    have hsum : (∑ i : Fin k, (f i.castSucc).1 * alpha ^ i.1) + (f (Fin.last k)).1 * alpha ^ k <
        alpha ^ k + (f (Fin.last k)).1 * alpha ^ k := Nat.add_lt_add_right hlt _
    have hring : alpha ^ k + (f (Fin.last k)).1 * alpha ^ k = ((f (Fin.last k)).1 + 1) * alpha ^ k := by ring
    omega

lemma decodeTuple_encodeTuple (m alpha : ℕ) (hα : 1 ≤ alpha) (f : Fin m → Fin alpha) :
    decodeTuple m alpha hα ⟨encodeTuple m alpha f, encodeTuple_lt m alpha f⟩ = f := by
  funext i
  apply Fin.ext
  simp only [decodeTuple, encodeTuple]
  -- Split ∑_{j : Fin m} into j < i, j = i, j > i
  have hsplit : ∑ j : Fin m, (f j).1 * alpha ^ j.1 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), (f j).1 * alpha ^ j.1) +
      (f i).1 * alpha ^ i.1 +
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.1 < j.1), (f j).1 * alpha ^ j.1) := by
    have hpart : ∀ j : Fin m, (f j).1 * alpha ^ j.1 =
        (if j.1 < i.1 then (f j).1 * alpha ^ j.1 else 0) +
        (if j = i then (f j).1 * alpha ^ j.1 else 0) +
        (if i.1 < j.1 then (f j).1 * alpha ^ j.1 else 0) := by
      intro j
      rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
      · have hne : j ≠ i := fun h => by subst h; omega
        simp [hlt, hne, Nat.not_lt_of_gt hlt]
      · have hji : j = i := Fin.ext heq
        subst hji; simp
      · have hne : j ≠ i := fun h => by subst h; omega
        simp [hgt, hne, Nat.not_lt_of_gt hgt]
    conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hpart j)]
    simp only [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsplit]
  -- Part 1: sum over j < i is < alpha ^ i.1
  have hlow : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), (f j).1 * alpha ^ j.1) < alpha ^ i.1 := by
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), (f j).1 * alpha ^ j.1 =
        encodeTuple i.1 alpha (fun k : Fin i.1 => f ⟨k.1, lt_trans k.2 i.2⟩) := by
      unfold encodeTuple
      refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (fun x : Fin i.1 => x.1) h)
      · intro k _; exact ⟨⟨k.1, lt_trans k.2 i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact encodeTuple_lt i.1 alpha _
  -- Part 2: sum over j > i is a multiple of alpha ^ (i.1 + 1)
  have hhigh : ∃ Q : ℕ, (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.1 < j.1), (f j).1 * alpha ^ j.1) =
      Q * (alpha * alpha ^ i.1) := by
    have hdvd : ∀ j ∈ Finset.univ.filter (fun j : Fin m => i.1 < j.1),
        (alpha * alpha ^ i.1) ∣ (f j).1 * alpha ^ j.1 := by
      intro j hj
      have hgt : i.1 + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hpow : alpha ^ j.1 = alpha ^ (j.1 - (i.1 + 1)) * (alpha * alpha ^ i.1) := by
        rw [← pow_succ', ← pow_add, Nat.sub_add_cancel hgt]
      rw [hpow, ← mul_assoc]
      exact dvd_mul_left _ _
    obtain ⟨Q, hQ⟩ := Finset.dvd_sum hdvd
    exact ⟨Q, by rw [hQ, mul_comm]⟩
  obtain ⟨Q, hQ⟩ := hhigh
  rw [hQ]
  set lo := ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), (f j).1 * alpha ^ j.1
  have hpow_pos : 0 < alpha ^ i.1 := Nat.pow_pos hα
  have hrearr : lo + (f i).1 * alpha ^ i.1 + Q * (alpha * alpha ^ i.1) =
      lo + ((f i).1 + Q * alpha) * alpha ^ i.1 := by ring
  rw [hrearr, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (f i).2]

/-- Canonical base-`alpha` equivalence `Fin (alpha^m) ≃ (Fin m → Fin alpha)`. -/
noncomputable def tupleEquiv (m alpha : ℕ) (hα : 1 ≤ alpha) : Fin (alpha ^ m) ≃ (Fin m → Fin alpha) :=
  Equiv.ofBijective (decodeTuple m alpha hα) <| by
    have hsurj : Function.Surjective (decodeTuple m alpha hα) := fun f =>
      ⟨⟨encodeTuple m alpha f, encodeTuple_lt m alpha f⟩, decodeTuple_encodeTuple m alpha hα f⟩
    have hcard : Fintype.card (Fin (alpha ^ m)) = Fintype.card (Fin m → Fin alpha) := by
      simp [Fintype.card_fun, Fintype.card_fin]
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩

lemma tupleEquiv_symm_val (m alpha : ℕ) (hα : 1 ≤ alpha) (f : Fin m → Fin alpha) :
    ((tupleEquiv m alpha hα).symm f).1 = encodeTuple m alpha f := by
  have h : (tupleEquiv m alpha hα) ⟨encodeTuple m alpha f, encodeTuple_lt m alpha f⟩ = f :=
    decodeTuple_encodeTuple m alpha hα f
  have hsymm := (tupleEquiv m alpha hα).symm_apply_eq.mpr h.symm
  exact congrArg Fin.val hsymm

private lemma listSumNat_eq_sum (L : List ℕ) :
    listSumNat L = ∑ x : Fin L.length, L.getD x.1 0 := by
  unfold listSumNat
  have hfold : ∀ (M : List ℕ) (init : ℕ), M.foldl (· + ·) init = init + M.sum := by
    intro M
    induction M with
    | nil => intro init; simp
    | cons a as ih => intro init; simp [ih, add_assoc]
  rw [hfold, zero_add]
  have hsum : L.sum = ∑ x : Fin L.length, L[x.1] := by
    rw [← List.sum_ofFn]
    congr 1
    exact (List.ofFn_getElem (xs := L)).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem x.2]; rfl

/-- Rational probability distribution on `Fin m → Fin alpha` defined by integer `weights`. -/
noncomputable def ratProbDist (m alpha : ℕ) (hα : 1 ≤ alpha) (weights : List ℕ)
    (hlen : weights.length = alpha ^ m) (hden : 0 < listSumNat weights) :
    ProbDist (Fin m → Fin alpha) where
  pmf f := (weights.getD (encodeTuple m alpha f) 0 : ℝ) / (listSumNat weights : ℝ)
  nonneg f := by positivity
  sum_one := by
    rw [← Finset.sum_div]
    have hsum : ∑ f : Fin m → Fin alpha, (weights.getD (encodeTuple m alpha f) 0 : ℝ) =
        (listSumNat weights : ℝ) := by
      have h1 : ∑ f : Fin m → Fin alpha, weights.getD (encodeTuple m alpha f) 0 = listSumNat weights := by
        rw [listSumNat_eq_sum]
        refine Finset.sum_bij (fun f _ => ⟨encodeTuple m alpha f, hlen.symm ▸ encodeTuple_lt m alpha f⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro f₁ _ f₂ _ h
          have hv : encodeTuple m alpha f₁ = encodeTuple m alpha f₂ := congrArg Fin.val h
          have h1 := decodeTuple_encodeTuple m alpha hα f₁
          have h2 := decodeTuple_encodeTuple m alpha hα f₂
          rw [← h1, ← h2]
          congr 1; exact Fin.ext hv
        · intro x _
          refine ⟨decodeTuple m alpha hα ⟨x.1, hlen ▸ x.2⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          have hinv := tupleEquiv_symm_val m alpha hα (decodeTuple m alpha hα ⟨x.1, hlen ▸ x.2⟩)
          have hback : (tupleEquiv m alpha hα).symm (decodeTuple m alpha hα ⟨x.1, hlen ▸ x.2⟩) = ⟨x.1, hlen ▸ x.2⟩ :=
            (tupleEquiv m alpha hα).symm_apply_apply ⟨x.1, hlen ▸ x.2⟩
          rw [hback] at hinv
          exact hinv.symm
        · intro _ _; rfl
      exact_mod_cast h1
    rw [hsum, div_self (Nat.cast_ne_zero.mpr hden.ne')]

/-! ## 2. Exact Error Bound for `hApproxEntry` -/

lemma sameProj_iff (m alpha : ℕ) (hα : 1 ≤ alpha) (A : Finset (Fin m))
    (x₁ x₂ : Fin (alpha ^ m)) :
    sameProj m alpha (finsetToBitmask A) x₁.1 x₂.1 = true ↔
      ∀ i ∈ A, decodeTuple m alpha hα x₁ i = decodeTuple m alpha hα x₂ i := by
  unfold sameProj decodeTuple
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    testBitNat_eq, decide_eq_true_eq]
  constructor
  · intro h i hi
    apply Fin.ext
    rcases h i.1 i.2 with hbit | heq
    · exfalso
      have ht := finsetToBitmask_testBit A i
      simp only [hi, decide_true] at ht
      rw [ht] at hbit; cases hbit
    · exact heq
  · intro h i hi
    by_cases hmem : (⟨i, hi⟩ : Fin m) ∈ A
    · right; exact congrArg Fin.val (h ⟨i, hi⟩ hmem)
    · left
      have ht := finsetToBitmask_testBit A ⟨i, hi⟩
      simpa [hmem] using ht

private lemma foldl_qrepAdd_cast {α : Type*} (L : List α) (f : α → QRep) (init : QRep) :
    (ratOfQRep (L.foldl (fun acc x => qrepAdd acc (f x)) init) : ℝ) =
      (ratOfQRep init : ℝ) + (L.map (fun x => (ratOfQRep (f x) : ℝ))).sum := by
  induction L generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ratOfQRep_add, Rat.cast_add]
    ring

lemma hApproxEntry_zero_eq (m alpha prec : ℕ) (hα : 1 ≤ alpha) (hprec : 1 ≤ prec)
    (weights : List ℕ) (hlen : weights.length = alpha ^ m) (hden : 0 < listSumNat weights) :
    ratOfQRep (hApproxEntry m alpha prec weights 0) = 0 := by
  unfold hApproxEntry
  have hsame : ∀ x₁ x₂ : ℕ, sameProj m alpha 0 x₁ x₂ = true := by
    intro x₁ x₂
    unfold sameProj
    rw [List.all_eq_true]
    intro i _
    simp [testBitNat_eq]
  have hreps : margReps m alpha 0 = [0] := by
    unfold margReps
    have hpos : 0 < alpha ^ m := Nat.pow_pos hα
    have hmem : ∀ x, x ∈ (List.range (alpha ^ m)).filter (fun x => !((List.range x).any (sameProj m alpha 0 x))) ↔ x = 0 := by
      intro x
      rw [List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨_, hno⟩
        by_contra hx0
        have h0in : 0 ∈ List.range x := List.mem_range.mpr (Nat.pos_of_ne_zero hx0)
        have hany : (List.range x).any (sameProj m alpha 0 x) = true :=
          List.any_eq_true.mpr ⟨0, h0in, hsame x 0⟩
        rw [hany] at hno; cases hno
      · rintro rfl; exact ⟨hpos, by simp⟩
    have hnd : ((List.range (alpha ^ m)).filter (fun x => !((List.range x).any (sameProj m alpha 0 x)))).Nodup :=
      List.nodup_range.filter _
    rcases hL : (List.range (alpha ^ m)).filter (fun x => !((List.range x).any (sameProj m alpha 0 x))) with _ | ⟨a, as⟩
    · have := (hmem 0).mpr rfl; rw [hL] at this; simp at this
    · have ha : a = 0 := (hmem a).mp (by rw [hL]; simp)
      subst ha
      cases as with
      | nil => rfl
      | cons b bs =>
        have hb : b = 0 := (hmem b).mp (by rw [hL]; simp)
        subst hb
        rw [hL, List.nodup_cons] at hnd
        exact absurd (List.mem_cons_self ..) hnd.1
  rw [hreps]
  simp only [List.foldl_cons, List.foldl_nil, ratOfQRep_add]
  have hq0 : ratOfQRep qrepZero = 0 := by simp [ratOfQRep, qrepZero, qrepDen]
  rw [hq0, zero_add]
  -- hApproxMargNum m alpha 0 weights 0 = listSumNat weights
  have hnum : hApproxMargNum m alpha 0 weights 0 = listSumNat weights := by
    unfold hApproxMargNum
    have hfilt : (List.range (alpha ^ m)).filter (sameProj m alpha 0 0) = List.range (alpha ^ m) := by
      rw [List.filter_eq_self]; intro x _; exact hsame 0 x
    rw [hfilt]
    have hfold : ∀ (n : ℕ) (init : ℕ),
        (List.range n).foldl (fun a x' => a + weights.getD x' 0) init =
          init + ∑ x : Fin n, weights.getD x.1 0 := by
      intro n
      induction n with
      | zero => intro init; simp
      | succ k ih =>
        intro init; rw [List.range_succ, List.foldl_concat, ih, Fin.sum_univ_castSucc]; simp [add_assoc]
    rw [hfold, zero_add, listSumNat_eq_sum]
    rw [← hlen]
  rw [hnum]
  -- log2InvApprox den den prec = 0
  set den := listSumNat weights
  have hlog0 : log2InvApprox den den prec = 0 := by
    unfold log2InvApprox
    have h0in : 0 ∈ (List.range (prec * den + 1)).filter
        (fun k => decide (den ^ prec ≤ den ^ prec * 2 ^ (k + 1))) := by
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨Nat.succ_pos _, Nat.le_mul_of_pos_right _ (by positivity)⟩
    set L := (List.range (prec * den + 1)).filter (fun k => decide (den ^ prec ≤ den ^ prec * 2 ^ (k + 1)))
    obtain ⟨hd, tl, hL⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h0in)
    have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    rw [hL, List.pairwise_cons] at hsorted
    rw [hL, List.mem_cons] at h0in
    have hhd0 : hd = 0 := by
      rcases h0in with rfl | htl
      · rfl
      · have := hsorted.1 0 htl; omega
    simp [L, hL, hhd0]
  unfold negPLogPApprox
  simp [hden.ne', hlog0, ratOfQRep, qrepDen]

lemma hApproxEntry_error (m alpha prec : ℕ) (hα : 1 ≤ alpha) (hprec : 1 ≤ prec)
    (weights : List ℕ) (hlen : weights.length = alpha ^ m) (hden : 0 < listSumNat weights)
    (A : Finset (Fin m)) :
    |(ratOfQRep (hApproxEntry m alpha prec weights (finsetToBitmask A)) : ℝ) -
      subsetEntropyVec (ratProbDist m alpha hα weights hlen hden) A| ≤
      (alpha ^ m : ℝ) / (prec : ℝ) := by
  set P := ratProbDist m alpha hα weights hlen hden
  set den := listSumNat weights
  set mask := finsetToBitmask A
  set reps := margReps m alpha mask
  have hreps_nd : reps.Nodup := List.nodup_range.filter _
  -- Project a Fin (alpha^m) to A → Fin alpha
  let projA : Fin (alpha ^ m) → (A → Fin alpha) := fun x i => decodeTuple m alpha hα x i.1
  -- Show reps is in bijection with (A → Fin alpha) via projA
  have hreps_lt : ∀ x ∈ reps, x < alpha ^ m := fun x hx =>
    List.mem_range.mp (List.mem_filter.mp hx).1
  have hreps_inj : ∀ x₁ (hx1 : x₁ ∈ reps), ∀ x₂ (hx2 : x₂ ∈ reps),
      projA ⟨x₁, hreps_lt x₁ hx1⟩ = projA ⟨x₂, hreps_lt x₂ hx2⟩ → x₁ = x₂ := by
    intro x₁ hx1 x₂ hx2 heq
    have hsame12 : sameProj m alpha mask x₁ x₂ = true := by
      rw [sameProj_iff m alpha hα A ⟨x₁, hreps_lt x₁ hx1⟩ ⟨x₂, hreps_lt x₂ hx2⟩]
      intro i hi; exact congrFun heq ⟨i, hi⟩
    have hsame21 : sameProj m alpha mask x₂ x₁ = true := by
      rw [sameProj_iff m alpha hα A ⟨x₂, hreps_lt x₂ hx2⟩ ⟨x₁, hreps_lt x₁ hx1⟩]
      intro i hi; exact (congrFun heq ⟨i, hi⟩).symm
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · exfalso
      have hno := (List.mem_filter.mp hx2).2
      have hany : (List.range x₂).any (sameProj m alpha mask x₂) = true :=
        List.any_eq_true.mpr ⟨x₁, List.mem_range.mpr hlt, hsame21⟩
      rw [hany] at hno; cases hno
    · rfl
    · exfalso
      have hno := (List.mem_filter.mp hx1).2
      have hany : (List.range x₁).any (sameProj m alpha mask x₁) = true :=
        List.any_eq_true.mpr ⟨x₂, List.mem_range.mpr hgt, hsame12⟩
      rw [hany] at hno; cases hno
  have hreps_surj : ∀ y : A → Fin alpha, ∃ x, ∃ hx : x ∈ reps, projA ⟨x, hreps_lt x hx⟩ = y := by
    intro y
    -- There exists at least one x < alpha^m with projA x = y (extend y by 0 outside A)
    let f : Fin m → Fin alpha := fun i => if hi : i ∈ A then y ⟨i, hi⟩ else ⟨0, hα⟩
    have hex : ∃ x : ℕ, ∃ hx : x < alpha ^ m, projA ⟨x, hx⟩ = y := by
      refine ⟨encodeTuple m alpha f, encodeTuple_lt m alpha f, ?_⟩
      funext ⟨i, hi⟩
      simp only [projA, decodeTuple_encodeTuple, f, hi, ↓reduceDIte]
    -- Take the least such x via Nat.find
    classical
    let xMin := Nat.find hex
    obtain ⟨hxLt, hxEq⟩ := Nat.find_spec hex
    have hxMem : xMin ∈ reps := by
      unfold reps margReps
      rw [List.mem_filter, List.mem_range]
      refine ⟨hxLt, ?_⟩
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range]
      intro z hz
      by_contra htrue
      have hst : sameProj m alpha mask xMin z = true := htrue
      have hzLt : z < alpha ^ m := lt_trans hz hxLt
      have hpeq : projA ⟨z, hzLt⟩ = y := by
        rw [← hxEq]; funext ⟨i, hi⟩
        have hst' : sameProj m alpha (finsetToBitmask A) xMin z = true := hst
        exact ((sameProj_iff m alpha hα A ⟨xMin, hxLt⟩ ⟨z, hzLt⟩).mp hst' i hi).symm
      exact Nat.find_min hex hz ⟨hzLt, hpeq⟩
    exact ⟨xMin, hxMem, hxEq⟩
  -- For each x ∈ reps, hApproxMargNum / den = marginal pmf at projA x
  have hmarg_eq : ∀ x (hx : x ∈ reps),
      ((hApproxMargNum m alpha mask weights x : ℝ) / (den : ℝ)) =
        (P.map (fun f (i : A) => f i.1)).pmf (projA ⟨x, hreps_lt x hx⟩) := by
    intro x hx
    simp only [ProbDist.map, P, ratProbDist]
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    unfold hApproxMargNum
    have hfold : ∀ (L : List ℕ) (init : ℕ),
        L.foldl (fun a x' => a + weights.getD x' 0) init = init + (L.map (fun x' => weights.getD x' 0)).sum := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons a as ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]
    rw [hfold, zero_add]
    have hnd : ((List.range (alpha ^ m)).filter (sameProj m alpha mask x)).Nodup :=
      List.nodup_range.filter _
    have hsum_nat : (((List.range (alpha ^ m)).filter (sameProj m alpha mask x)).map
        (fun x' => weights.getD x' 0)).sum =
      ∑ x' ∈ ((List.range (alpha ^ m)).filter (sameProj m alpha mask x)).toFinset, weights.getD x' 0 :=
      (List.sum_toFinset _ hnd).symm
    rw [hsum_nat]
    have hcast : (∑ x' ∈ ((List.range (alpha ^ m)).filter (sameProj m alpha mask x)).toFinset,
        (weights.getD x' 0 : ℝ)) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin alpha => (fun i : A => f i.1) = projA ⟨x, hreps_lt x hx⟩),
        (weights.getD (encodeTuple m alpha f) 0 : ℝ) := by
      refine Finset.sum_bij (fun x' hx' => decodeTuple m alpha hα ⟨x',
        List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx')).1⟩) ?_ ?_ ?_ ?_
      · intro x' hx'
        have hm := List.mem_filter.mp (List.mem_toFinset.mp hx')
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext ⟨i, hi⟩
        exact ((sameProj_iff m alpha hα A ⟨x, hreps_lt x hx⟩ ⟨x', List.mem_range.mp hm.1⟩).mp hm.2 i hi).symm
      · intro x₁ hx1 x₂ hx2 heq
        have h1 : x₁ < alpha ^ m := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx1)).1
        have h2 : x₂ < alpha ^ m := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx2)).1
        exact congrArg Fin.val ((tupleEquiv m alpha hα).injective heq)
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hlt := encodeTuple_lt m alpha f
        have hsame : sameProj m alpha mask x (encodeTuple m alpha f) = true := by
          rw [sameProj_iff m alpha hα A ⟨x, hreps_lt x hx⟩ ⟨encodeTuple m alpha f, hlt⟩]
          intro i hi
          have hdec := decodeTuple_encodeTuple m alpha hα f
          rw [hdec]
          exact (congrFun hf ⟨i, hi⟩).symm
        exact ⟨encodeTuple m alpha f, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hsame⟩),
          decodeTuple_encodeTuple m alpha hα f⟩
      · intro x' hx'
        have h1 : x' < alpha ^ m := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx')).1
        have hinv := tupleEquiv_symm_val m alpha hα (decodeTuple m alpha hα ⟨x', h1⟩)
        have hback : (tupleEquiv m alpha hα).symm (decodeTuple m alpha hα ⟨x', h1⟩) = ⟨x', h1⟩ :=
          (tupleEquiv m alpha hα).symm_apply_apply ⟨x', h1⟩
        rw [hback] at hinv
        rw [← hinv]
    rw [← hcast]; push_cast; rfl
  -- Bound hApproxMargNum ≤ den
  have hnum_le : ∀ x ∈ reps, hApproxMargNum m alpha mask weights x ≤ den := by
    intro x hx
    have hpmf_le : (P.map (fun f (i : A) => f i.1)).pmf (projA ⟨x, hreps_lt x hx⟩) ≤ 1 := by
      have hsum1 := (P.map (fun f (i : A) => f i.1)).sum_one
      have hsingle := Finset.single_le_sum (f := (P.map (fun f (i : A) => f i.1)).pmf)
        (fun y _ => (P.map _).nonneg y) (Finset.mem_univ (projA ⟨x, hreps_lt x hx⟩))
      linarith
    rw [← hmarg_eq x hx, div_le_one (Nat.cast_pos.mpr hden)] at hpmf_le
    exact_mod_cast hpmf_le
  -- Rewrite both sums over reps.toFinset and apply negPLogPApprox_error!
  have hLHS : (ratOfQRep (hApproxEntry m alpha prec weights mask) : ℝ) =
      ∑ x ∈ reps.toFinset, (ratOfQRep (negPLogPApprox (hApproxMargNum m alpha mask weights x) den prec) : ℝ) := by
    unfold hApproxEntry
    rw [foldl_qrepAdd_cast]
    have hq0 : (ratOfQRep qrepZero : ℝ) = 0 := by simp [ratOfQRep, qrepZero, qrepDen]
    rw [hq0, zero_add]
    exact (List.sum_toFinset _ hreps_nd).symm
  have hRHS : subsetEntropyVec P A =
      ∑ x ∈ reps.toFinset, negPLogP ((hApproxMargNum m alpha mask weights x : ℝ) / (den : ℝ)) := by
    unfold subsetEntropyVec shannonEntropy
    symm
    refine Finset.sum_bij (fun x hx => projA ⟨x, hreps_lt x (List.mem_toFinset.mp hx)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx1 x₂ hx2 heq
      exact hreps_inj x₁ (List.mem_toFinset.mp hx1) x₂ (List.mem_toFinset.mp hx2) heq
    · intro y _
      obtain ⟨x, hx, hxy⟩ := hreps_surj y
      exact ⟨x, List.mem_toFinset.mpr hx, hxy⟩
    · intro x hx
      rw [hmarg_eq x (List.mem_toFinset.mp hx)]
  rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
  have hlen_le : reps.toFinset.card ≤ alpha ^ m := by
    rw [List.toFinset_card_of_nodup hreps_nd]
    calc reps.length ≤ (List.range (alpha ^ m)).length := List.length_filter_le _ _
      _ = alpha ^ m := List.length_range
  calc |∑ x ∈ reps.toFinset,
          ((ratOfQRep (negPLogPApprox (hApproxMargNum m alpha mask weights x) den prec) : ℝ) -
            negPLogP ((hApproxMargNum m alpha mask weights x : ℝ) / (den : ℝ)))|
      ≤ ∑ x ∈ reps.toFinset,
          |(ratOfQRep (negPLogPApprox (hApproxMargNum m alpha mask weights x) den prec) : ℝ) -
            negPLogP ((hApproxMargNum m alpha mask weights x : ℝ) / (den : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ reps.toFinset, (1 / (prec : ℝ)) :=
        Finset.sum_le_sum fun x hx => negPLogPApprox_error (hnum_le x (List.mem_toFinset.mp hx)) hden hprec
    _ = (reps.toFinset.card : ℝ) * (1 / (prec : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (alpha ^ m : ℝ) * (1 / (prec : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_le) (by positivity)
    _ = (alpha ^ m : ℝ) / (prec : ℝ) := by ring

/-! ## 3. Soundness and Completeness of `intCentersAt` / `intBoxesAt` -/

private lemma finsetToBitmask_univ (m : ℕ) :
    finsetToBitmask (Finset.univ : Finset (Fin m)) = 2 ^ m - 1 := by
  unfold finsetToBitmask
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

lemma intCentersAt_nonempty (m : ℕ) (bQ εQ : QRep) (t : ℕ) :
    intCentersAt m bQ εQ t ≠ [] := by
  unfold intCentersAt; exact List.cons_ne_nil _ _

lemma intCentersAt_mono (m : ℕ) (bQ εQ : QRep) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    ∀ hVec ∈ intCentersAt m bQ εQ t₁, hVec ∈ intCentersAt m bQ εQ t₂ := by
  intro hVec hh
  unfold intCentersAt at hh ⊢
  rcases List.mem_cons.mp hh with rfl | htl
  · exact List.mem_cons_self ..
  · apply List.mem_cons_of_mem
    rw [List.mem_flatMap] at htl ⊢
    rcases htl with ⟨k, hk, hmem⟩
    exact ⟨k, List.mem_range.mpr (by have := List.mem_range.mp hk; omega), hmem⟩

lemma intBoxesAt_mono (m : ℕ) (bQ εQ : QRep) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    ∀ qb ∈ intBoxesAt m bQ εQ t₁, qb ∈ intBoxesAt m bQ εQ t₂ := by
  intro qb hqb
  unfold intBoxesAt at hqb ⊢
  rcases List.mem_map.mp hqb with ⟨hVec, hh, rfl⟩
  exact List.mem_map.mpr ⟨hVec, intCentersAt_mono m bQ εQ hle hVec hh, rfl⟩

lemma intCentersAt_sound (m : ℕ) (bQ εQ : QRep) (hb : 0 < ratOfQRep bQ) (hε : 0 < ratOfQRep εQ) (t : ℕ) :
    ∀ hVec ∈ intCentersAt m bQ εQ t,
      ratOfQRep (hVec.getD 0 qrepZero) = 0 ∧
      ∃ z ∈ KmSlice m (ratOfQRep bQ : ℝ),
        supDist (fun A => (decodeRatVec m hVec A : ℝ)) z < (ratOfQRep εQ : ℝ) / 4 := by
  intro hVec hh
  have hbR : (0 : ℝ) < (ratOfQRep bQ : ℝ) := by exact_mod_cast hb
  have hεR : (0 : ℝ) < (ratOfQRep εQ : ℝ) := by exact_mod_cast hε
  unfold intCentersAt at hh
  rcases List.mem_cons.mp hh with rfl | htl
  · refine ⟨?_, fun _ => 0, ⟨fun δ hδ => ⟨fun _ => 0, zero_isEntropic m, fun _ => by simpa using hδ⟩, hbR.le⟩, ?_⟩
    · have hget : (List.replicate (2 ^ m) qrepZero).getD 0 qrepZero = qrepZero := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
        simp
      rw [hget]; simp [ratOfQRep, qrepZero, qrepDen]
    · unfold supDist; rw [Finset.sup'_lt_iff]; intro A _
      have hget : (List.replicate (2 ^ m) qrepZero).getD (finsetToBitmask A) qrepZero = qrepZero := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [finsetToBitmask_lt A])]
        simp
      unfold decodeRatVec
      change |(ratOfQRep ((List.replicate (2 ^ m) qrepZero).getD (finsetToBitmask A) qrepZero) : ℝ) - 0| < _
      rw [hget]; simp only [ratOfQRep, qrepZero, qrepDen, Nat.cast_zero, sub_self, zero_div, Rat.cast_zero, abs_zero]
      exact div_pos hεR (by norm_num)
  · rw [List.mem_flatMap] at htl
    rcases htl with ⟨k, _, hmemk⟩
    cases hdec : Encodable.decode (α := ℕ × ℕ × List ℕ) k with
    | none => rw [hdec] at hmemk; cases hmemk
    | some p =>
      rw [hdec] at hmemk
      rcases p with ⟨alpha, prec, weights⟩
      dsimp only at hmemk
      split_ifs at hmemk with hval
      · rw [List.mem_singleton] at hmemk; subst hmemk
        unfold intValid at hval
        simp only [Bool.and_eq_true, decide_eq_true_eq, qrepLt_iff] at hval
        obtain ⟨⟨⟨⟨⟨hα, hprec⟩, hlen⟩, hden⟩, herr_lt⟩, htop_lt⟩ := hval
        set P := ratProbDist m alpha hα weights hlen hden
        have hget0 : (hApproxVec m alpha prec weights).getD 0 qrepZero =
            hApproxEntry m alpha prec weights 0 := by
          unfold hApproxVec
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]; simp
        have hzero : ratOfQRep ((hApproxVec m alpha prec weights).getD 0 qrepZero) = 0 := by
          rw [hget0]; exact hApproxEntry_zero_eq m alpha prec hα hprec weights hlen hden
        have herr_val : (ratOfQRep (alpha ^ m, 0, prec) : ℝ) = (alpha ^ m : ℝ) / (prec : ℝ) := by
          unfold ratOfQRep qrepDen
          rw [Nat.max_eq_right hprec]; push_cast; ring
        have herr_ltR : (alpha ^ m : ℝ) / (prec : ℝ) < (ratOfQRep εQ : ℝ) / 8 := by
          rw [ratOfQRep_divPos _ _ (by rw [ratOfQRep_ofNat]; norm_num), ratOfQRep_ofNat] at herr_lt
          have hR : (ratOfQRep (alpha ^ m, 0, prec) : ℝ) < (ratOfQRep εQ : ℝ) / 8 := by exact_mod_cast herr_lt
          rwa [herr_val] at hR
        have hgetA : ∀ A : Finset (Fin m),
            (hApproxVec m alpha prec weights).getD (finsetToBitmask A) qrepZero =
              hApproxEntry m alpha prec weights (finsetToBitmask A) := fun A => by
          unfold hApproxVec
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [finsetToBitmask_lt A])]; simp
        have hdistA : ∀ A : Finset (Fin m),
            |(decodeRatVec m (hApproxVec m alpha prec weights) A : ℝ) - subsetEntropyVec P A| ≤
              (alpha ^ m : ℝ) / (prec : ℝ) := fun A => by
          unfold decodeRatVec
          change |(ratOfQRep ((hApproxVec m alpha prec weights).getD (finsetToBitmask A) qrepZero) : ℝ) - _| ≤ _
          rw [hgetA A]
          exact hApproxEntry_error m alpha prec hα hprec weights hlen hden A
        -- Show subsetEntropyVec P ∈ KmSlice m (ratOfQRep bQ)
        have htop_mask : finsetToBitmask (Finset.univ : Finset (Fin m)) = 2 ^ m - 1 :=
          finsetToBitmask_univ m
        have htop_le : subsetEntropyVec P Finset.univ ≤ (ratOfQRep bQ : ℝ) := by
          rw [ratOfQRep_add] at htop_lt
          have htopR : (ratOfQRep ((hApproxVec m alpha prec weights).getD (2 ^ m - 1) qrepZero) : ℝ) +
              (ratOfQRep (alpha ^ m, 0, prec) : ℝ) < (ratOfQRep bQ : ℝ) := by exact_mod_cast htop_lt
          rw [herr_val, ← htop_mask] at htopR
          have h1 := (abs_le.mp (hdistA Finset.univ)).1
          change -((alpha ^ m : ℝ) / (prec : ℝ)) ≤
            (ratOfQRep ((hApproxVec m alpha prec weights).getD (finsetToBitmask Finset.univ) qrepZero) : ℝ) -
              subsetEntropyVec P Finset.univ at h1
          linarith
        have hP_mem : subsetEntropyVec P ∈ KmSlice m (ratOfQRep bQ : ℝ) :=
          ⟨fun δ hδ => ⟨subsetEntropyVec P, ⟨alpha, P, fun _ => rfl⟩, fun _ => by simpa using hδ⟩, htop_le⟩
        refine ⟨hzero, subsetEntropyVec P, hP_mem, ?_⟩
        unfold supDist; rw [Finset.sup'_lt_iff]
        intro A _; exact lt_of_le_of_lt (hdistA A) (by linarith)
      · cases hmemk

lemma intBoxesAt_sound (m : ℕ) (bQ εQ : QRep) (hb : 0 < ratOfQRep bQ) (hε : 0 < ratOfQRep εQ) (t : ℕ) :
    ∀ qb ∈ intBoxesAt m bQ εQ t,
      ∃ hVec ∈ intCentersAt m bQ εQ t,
        ∀ x : Fin (2 ^ m - 1) → ℝ, memRatBoxReal x (decodeQBox (2 ^ m - 1) qb) →
          ∀ A : Finset (Fin m), |liftCoordExec m x A - (decodeRatVec m hVec A : ℝ)| < 3 * (ratOfQRep εQ : ℝ) / 4 := by
  intro qb hqb
  unfold intBoxesAt at hqb
  rcases List.mem_map.mp hqb with ⟨hVec, hhVec, rfl⟩
  have hzero := (intCentersAt_sound m bQ εQ hb hε t hVec hhVec).1
  refine ⟨hVec, hhVec, fun x hmem A => ?_⟩
  have hrad : (ratOfQRep (qrepDivPos (qrepMul (qrepOfNat 3) εQ) (qrepOfNat 4)) : ℝ) =
      3 * (ratOfQRep εQ : ℝ) / 4 := by
    rw [ratOfQRep_divPos _ _ (by rw [ratOfQRep_ofNat]; norm_num), ratOfQRep_mul,
        ratOfQRep_ofNat, ratOfQRep_ofNat]
    push_cast; ring
  by_cases hA : A.Nonempty
  · have hpos : 0 < finsetToBitmask A := by
      have hne : finsetToBitmask A ≠ 0 := fun h =>
        Finset.nonempty_iff_ne_empty.mp hA ((finsetToBitmask_eq_zero_iff A).mp h)
      omega
    have htail : hVec.tail.getD (finsetToBitmask A - 1) qrepZero = hVec.getD (finsetToBitmask A) qrepZero := by
      cases hVec with
      | nil => simp
      | cons hd tl =>
        simp only [List.tail_cons]
        have hsub : finsetToBitmask A = (finsetToBitmask A - 1) + 1 := by omega
        conv_rhs => rw [hsub]
        simp [List.getD_eq_getElem?_getD]
    have hj := hmem (nonemptySubsetsEquivExec m ⟨A, hA⟩)
    change |x (nonemptySubsetsEquivExec m ⟨A, hA⟩) -
        (ratOfQRep (hVec.tail.getD (finsetToBitmask A - 1) qrepZero) : ℝ)| <
      (ratOfQRep (qrepDivPos (qrepMul (qrepOfNat 3) εQ) (qrepOfNat 4)) : ℝ) at hj
    rw [htail, hrad] at hj
    simpa [liftCoordExec, hA, decodeRatVec, qrepZero] using hj
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAe
    have h0 : (decodeRatVec m hVec ∅ : ℝ) = 0 := by
      unfold decodeRatVec; rw [finsetToBitmask_empty]; exact_mod_cast hzero
    rw [h0]; simp [liftCoordExec]
    have hεR : (0 : ℝ) < (ratOfQRep εQ : ℝ) := by exact_mod_cast hε
    positivity

private lemma continuous_negPLogP : Continuous negPLogP := by
  have heq : negPLogP = fun p : ℝ => if p ≤ 0 then 0 else -(p * Real.log p) / Real.log 2 := by
    funext p; unfold negPLogP log2; split_ifs <;> ring
  rw [heq]
  have hcont_mul : Continuous (fun p : ℝ => -(p * Real.log p) / Real.log 2) :=
    (Real.continuous_mul_log.neg).div_const _
  refine Continuous.if ?_ continuous_const hcont_mul
  intro a ha
  have ha0 : a = 0 := by
    have h1 : a ∈ frontier {p : ℝ | p ≤ 0} := ha
    have hcl : closure {p : ℝ | p ≤ 0} = {p : ℝ | p ≤ 0} := isClosed_Iic.closure_eq
    have hint : interior {p : ℝ | p ≤ 0} = {p : ℝ | p < 0} := interior_Iic
    rw [frontier, hcl, hint] at h1
    simp only [Set.mem_diff, Set.mem_setOf_eq, not_lt] at h1
    linarith
  subst ha0; simp

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ) (L : ι → ℝ)
    (hF : ∀ i ∈ s, Filter.Tendsto (F i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun M => ∑ i ∈ s, F i M) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma tendsto_subsetEntropyVec {m alpha : ℕ}
    (Pseq : ℕ → ProbDist (Fin m → Fin alpha)) (P : ProbDist (Fin m → Fin alpha))
    (h : ∀ f, Filter.Tendsto (fun M => (Pseq M).pmf f) Filter.atTop (nhds (P.pmf f)))
    (A : Finset (Fin m)) :
    Filter.Tendsto (fun M => subsetEntropyVec (Pseq M) A) Filter.atTop (nhds (subsetEntropyVec P A)) := by
  unfold subsetEntropyVec shannonEntropy
  let proj : (Fin m → Fin alpha) → ({ i : Fin m // i ∈ A } → Fin alpha) := fun x i => x i.1
  have hmarg : ∀ y : { i : Fin m // i ∈ A } → Fin alpha,
      Filter.Tendsto (fun M => ((Pseq M).map proj).pmf y) Filter.atTop (nhds ((P.map proj).pmf y)) := by
    intro y
    unfold ProbDist.map
    dsimp only
    exact tendsto_finset_sum' _ _ _ fun f _ => by
      split_ifs
      · exact h f
      · exact tendsto_const_nhds
  exact tendsto_finset_sum' Finset.univ
    (fun y M => negPLogP (((Pseq M).map proj).pmf y))
    (fun y => negPLogP ((P.map proj).pmf y)) fun y _ =>
      continuous_negPLogP.continuousAt.tendsto.comp (hmarg y)

set_option maxHeartbeats 600000 in
lemma intBoxesAt_complete (m : ℕ) (hm : 1 ≤ m) (bQ εQ : QRep)
    (hb : 0 < ratOfQRep bQ) (hε : 0 < ratOfQRep εQ)
    (x : Fin (2 ^ m - 1) → ℝ) (hxK : liftCoordExec m x ∈ KmSlice m (ratOfQRep bQ : ℝ)) :
    ∃ t : ℕ, ∃ qb ∈ intBoxesAt m bQ εQ t, memRatBoxReal x (decodeQBox (2 ^ m - 1) qb) := by
  have hbR : (0 : ℝ) < (ratOfQRep bQ : ℝ) := by exact_mod_cast hb
  have hεR : (0 : ℝ) < (ratOfQRep εQ : ℝ) := by exact_mod_cast hε
  have hrad : (ratOfQRep (qrepDivPos (qrepMul (qrepOfNat 3) εQ) (qrepOfNat 4)) : ℝ) =
      3 * (ratOfQRep εQ : ℝ) / 4 := by
    rw [ratOfQRep_divPos _ _ (by rw [ratOfQRep_ofNat]; norm_num), ratOfQRep_mul,
        ratOfQRep_ofNat, ratOfQRep_ofNat]
    push_cast; ring
  let z := liftCoordExec m x
  have hz_poly := almostEntropic_isPolymatroid hxK.1
  by_cases hz0 : z Finset.univ = 0
  · -- z = 0, covered at t = 0 by the zero box!
    refine ⟨0, ((List.replicate (2 ^ m) qrepZero).tail, qrepDivPos (qrepMul (qrepOfNat 3) εQ) (qrepOfNat 4)),
      List.mem_map.mpr ⟨List.replicate (2 ^ m) qrepZero, List.mem_cons_self .., rfl⟩, ?_⟩
    intro j
    dsimp only [decodeQBox]
    have hxj0 : x j = 0 := by
      have hA : z ((nonemptySubsetsEquivExec m).symm j).1 = x j := by
        have hne := ((nonemptySubsetsEquivExec m).symm j).2
        simp [z, liftCoordExec, hne]
      have hge0 : 0 ≤ z ((nonemptySubsetsEquivExec m).symm j).1 :=
        hz_poly.1 ▸ hz_poly.2.1 ∅ _ (Finset.empty_subset _)
      have hle0 : z ((nonemptySubsetsEquivExec m).symm j).1 ≤ z Finset.univ :=
        hz_poly.2.1 _ Finset.univ (Finset.subset_univ _)
      linarith
    have hget : (List.replicate (2 ^ m) qrepZero).tail.getD j.1 qrepZero = qrepZero := by
      have hlen : (List.replicate (2 ^ m) qrepZero).tail.length = 2 ^ m - 1 := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.2)]
      have h2pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2pos.ne'
      simp [hk, List.replicate_succ]
    rw [hxj0, hget, hrad]
    have h0 : (ratOfQRep qrepZero : ℝ) = 0 := by simp [ratOfQRep, qrepZero, qrepDen]
    rw [h0, sub_zero, abs_zero]
    linarith
  · -- Scale z' = (1 - lam) • z with small lam ∈ (0, 1) so z'(univ) < b and supDist z z' < ε / 8
    have hz_pos : 0 < z Finset.univ := by
      have hnn : 0 ≤ z Finset.univ := hz_poly.1 ▸ hz_poly.2.1 ∅ _ (Finset.empty_subset _)
      exact lt_of_le_of_ne hnn (Ne.symm hz0)
    let lam : ℝ := min (1 / 2) ((ratOfQRep εQ : ℝ) / (16 * (ratOfQRep bQ : ℝ)))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
    have hlam_lt1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z' : Finset (Fin m) → ℝ := (1 - lam) • z
    have hz'_K : InAlmostEntropicCone m z' := almostEntropic_smul hxK.1 (by linarith)
    have hz'_lt_b : z' Finset.univ < (ratOfQRep bQ : ℝ) := by
      simp only [z', Pi.smul_apply, smul_eq_mul]
      nlinarith [hxK.2]
    have hzz' : ∀ A : Finset (Fin m), |z A - z' A| < (ratOfQRep εQ : ℝ) / 8 := by
      intro A
      simp only [z', Pi.smul_apply, smul_eq_mul]
      have hdiff : z A - (1 - lam) * z A = lam * z A := by ring
      rw [hdiff, abs_mul, abs_of_pos hlam_pos]
      have hnn : 0 ≤ z A := hz_poly.1 ▸ hz_poly.2.1 ∅ _ (Finset.empty_subset _)
      have hle : z A ≤ (ratOfQRep bQ : ℝ) := le_trans (hz_poly.2.1 A Finset.univ (Finset.subset_univ A)) hxK.2
      rw [abs_of_nonneg hnn]
      have hlam_le : lam ≤ (ratOfQRep εQ : ℝ) / (16 * (ratOfQRep bQ : ℝ)) := min_le_right _ _
      have hmul : lam * (ratOfQRep bQ : ℝ) ≤ (ratOfQRep εQ : ℝ) / 16 := by
        have := mul_le_mul_of_nonneg_right hlam_le hbR.le
        have h16 : (ratOfQRep εQ : ℝ) / (16 * (ratOfQRep bQ : ℝ)) * (ratOfQRep bQ : ℝ) = (ratOfQRep εQ : ℝ) / 16 := by
          field_simp
        linarith
      nlinarith
    -- Choose δ = min (ε / 8) ((b - z'(univ)) / 4) > 0
    let δ : ℝ := min ((ratOfQRep εQ : ℝ) / 8) (((ratOfQRep bQ : ℝ) - z' Finset.univ) / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    -- Pick entropic vector H_P within δ of z'
    obtain ⟨h', ⟨alpha, P, hP_eq⟩, hh'_near⟩ := hz'_K δ hδ_pos
    have hα : 1 ≤ alpha := by
      by_contra h0
      have ha0 : alpha = 0 := by omega
      subst ha0
      have hEmpty : IsEmpty (Fin m → Fin 0) := ⟨fun f => Fin.elim0 (f ⟨0, hm⟩)⟩
      have hsum := P.sum_one
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum; norm_num at hsum
    -- Approximate P by rational PMFs P_M with weights w_M(x) = ⌊M * P(decodeTuple x)⌋ + 1
    let wOf : ℕ → List ℕ := fun M =>
      (List.range (alpha ^ m)).map fun x =>
        if hx : x < alpha ^ m then Nat.floor ((M : ℝ) * P.pmf (decodeTuple m alpha hα ⟨x, hx⟩)) + 1 else 1
    have hw_len : ∀ M, (wOf M).length = alpha ^ m := fun M => by simp [wOf]
    have hw_get : ∀ M (x : Fin (alpha ^ m)),
        (wOf M).getD x.1 0 = Nat.floor ((M : ℝ) * P.pmf (decodeTuple m alpha hα x)) + 1 := by
      intro M x
      unfold wOf
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [x.2])]
      simp [x.2]
    have hw_den_pos : ∀ M, 0 < listSumNat (wOf M) := fun M => by
      rw [listSumNat_eq_sum]
      have hpos : 0 < (wOf M).length := by rw [hw_len]; exact Nat.pow_pos hα
      have hle := Finset.single_le_sum (f := fun i : Fin (wOf M).length => (wOf M).getD i.1 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, hpos⟩)
      have h1 : (wOf M).getD 0 0 = Nat.floor ((M : ℝ) * P.pmf (decodeTuple m alpha hα ⟨0, Nat.pow_pos hα⟩)) + 1 :=
        hw_get M ⟨0, Nat.pow_pos hα⟩
      have hge1 : 1 ≤ (wOf M).getD 0 0 := by rw [h1]; omega
      exact lt_of_lt_of_le Nat.zero_lt_one (le_trans hge1 hle)
    -- Show pmf of ratProbDist (wOf M) tends to P.pmf as M → ∞
    have htend_pmf : ∀ f : Fin m → Fin alpha,
        Filter.Tendsto (fun M : ℕ => (ratProbDist m alpha hα (wOf M) (hw_len M) (hw_den_pos M)).pmf f)
          Filter.atTop (nhds (P.pmf f)) := by
      intro f
      have hden_bounds : ∀ M : ℕ,
          (M : ℝ) ≤ (listSumNat (wOf M) : ℝ) ∧ (listSumNat (wOf M) : ℝ) ≤ (M : ℝ) + (alpha ^ m : ℝ) := by
        intro M
        have hsum_eq : (listSumNat (wOf M) : ℝ) =
            ∑ x : Fin (alpha ^ m), ((Nat.floor ((M : ℝ) * P.pmf (decodeTuple m alpha hα x)) : ℝ) + 1) := by
          rw [listSumNat_eq_sum]
          have h1 : ∑ i : Fin (wOf M).length, (wOf M).getD i.1 0 =
              ∑ x : Fin (alpha ^ m), (wOf M).getD x.1 0 := by
            refine Finset.sum_bij (fun i _ => ⟨i.1, (hw_len M) ▸ i.2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin (alpha ^ m) => x.1) h)
            · intro x _; exact ⟨⟨x.1, (hw_len M).symm ▸ x.2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [h1]; push_cast
          refine Finset.sum_congr rfl fun x _ => by rw [hw_get M x]; push_cast; rfl
        have hsumP : ∑ x : Fin (alpha ^ m), P.pmf (decodeTuple m alpha hα x) = 1 := by
          change ∑ x : Fin (alpha ^ m), P.pmf (tupleEquiv m alpha hα x) = 1
          rw [Equiv.sum_comp (tupleEquiv m alpha hα) P.pmf]; exact P.sum_one
        rw [hsum_eq]
        constructor
        · calc (M : ℝ) = ∑ x : Fin (alpha ^ m), (M : ℝ) * P.pmf (decodeTuple m alpha hα x) := by
                rw [← Finset.mul_sum, hsumP, mul_one]
            _ ≤ ∑ x : Fin (alpha ^ m), ((Nat.floor ((M : ℝ) * P.pmf (decodeTuple m alpha hα x)) : ℝ) + 1) :=
                Finset.sum_le_sum fun x _ => (Nat.lt_floor_add_one _).le
        · calc ∑ x : Fin (alpha ^ m), ((Nat.floor ((M : ℝ) * P.pmf (decodeTuple m alpha hα x)) : ℝ) + 1)
              ≤ ∑ x : Fin (alpha ^ m), ((M : ℝ) * P.pmf (decodeTuple m alpha hα x) + 1) :=
                Finset.sum_le_sum fun x _ => by
                  linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (P.nonneg (decodeTuple m alpha hα x)))]
            _ = (M : ℝ) * (∑ x : Fin (alpha ^ m), P.pmf (decodeTuple m alpha hα x)) + (alpha ^ m : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; rfl
            _ = (M : ℝ) + (alpha ^ m : ℝ) := by rw [hsumP, mul_one]
      -- Squeeze (wOf M)[encodeTuple f] / den between (M * P f) / (M + alpha^m) and (M * P f + 1) / M
      have hlow : Filter.Tendsto (fun M : ℕ => ((M : ℝ) * P.pmf f) / ((M : ℝ) + (alpha ^ m : ℝ)))
          Filter.atTop (nhds (P.pmf f)) := by
        have hdiv : Filter.Tendsto (fun M : ℕ => (M : ℝ) / ((M : ℝ) + (alpha ^ m : ℝ))) Filter.atTop (nhds 1) := by
          have h1 : ∀ᶠ M : ℕ in Filter.atTop,
              (M : ℝ) / ((M : ℝ) + (alpha ^ m : ℝ)) = 1 / (1 + (alpha ^ m : ℝ) / (M : ℝ)) := by
            filter_upwards [Filter.eventually_gt_atTop 0] with M hM
            have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
            have hsum_ne : (M : ℝ) + (alpha ^ m : ℝ) ≠ 0 := by positivity
            have h1_ne : 1 + (alpha ^ m : ℝ) / (M : ℝ) ≠ 0 := by positivity
            field_simp
          rw [Filter.tendsto_congr' h1]
          have h0 : Filter.Tendsto (fun M : ℕ => (alpha ^ m : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have h10 : (1 : ℝ) + 0 ≠ 0 := by norm_num
          have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).inv₀ h10
          simpa [one_div] using hinv
        have hmul := hdiv.mul_const (P.pmf f)
        simpa [mul_div_right_comm, one_mul] using hmul
      have hhigh : Filter.Tendsto (fun M : ℕ => ((M : ℝ) * P.pmf f + 1) / (M : ℝ))
          Filter.atTop (nhds (P.pmf f)) := by
        have h1 : ∀ᶠ M : ℕ in Filter.atTop,
            ((M : ℝ) * P.pmf f + 1) / (M : ℝ) = P.pmf f + 1 / (M : ℝ) := by
          filter_upwards [Filter.eventually_gt_atTop 0] with M hM
          have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
          field_simp
        rw [Filter.tendsto_congr' h1]
        have h0 : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := P.pmf f)).add h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop 0] with M hM
        simp only [ratProbDist]
        have hget := hw_get M ⟨encodeTuple m alpha f, encodeTuple_lt m alpha f⟩
        rw [decodeTuple_encodeTuple] at hget
        rw [hget]
        have hpf : 0 ≤ P.pmf f := P.nonneg f
        have hnum_ge : (M : ℝ) * P.pmf f ≤ ((Nat.floor ((M : ℝ) * P.pmf f) + 1 : ℕ) : ℝ) := by
          push_cast; exact (Nat.lt_floor_add_one _).le
        have hden_le := (hden_bounds M).2
        have hden_pos : (0 : ℝ) < (listSumNat (wOf M) : ℝ) := Nat.cast_pos.mpr (hw_den_pos M)
        exact div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
      · filter_upwards [Filter.eventually_gt_atTop 0] with M hM
        simp only [ratProbDist]
        have hget := hw_get M ⟨encodeTuple m alpha f, encodeTuple_lt m alpha f⟩
        rw [decodeTuple_encodeTuple] at hget
        rw [hget]
        have hpf : 0 ≤ P.pmf f := P.nonneg f
        have hnum_le : ((Nat.floor ((M : ℝ) * P.pmf f) + 1 : ℕ) : ℝ) ≤ (M : ℝ) * P.pmf f + 1 := by
          push_cast; linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hpf)]
        have hden_ge := (hden_bounds M).1
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        exact div_le_div₀ (by positivity) hnum_le hM_pos hden_ge
    -- By continuity of negPLogP, subsetEntropyVec (ratProbDist (wOf M)) A → subsetEntropyVec P A for each A
    have htend_H : ∀ A : Finset (Fin m),
        Filter.Tendsto (fun M : ℕ => subsetEntropyVec (ratProbDist m alpha hα (wOf M) (hw_len M) (hw_den_pos M)) A)
          Filter.atTop (nhds (subsetEntropyVec P A)) :=
      tendsto_subsetEntropyVec (fun M => ratProbDist m alpha hα (wOf M) (hw_len M) (hw_den_pos M)) P htend_pmf
    -- Extract a single M working for all A : Finset (Fin m) simultaneously
    have hev_all : ∀ᶠ M : ℕ in Filter.atTop, ∀ A : Finset (Fin m),
        |subsetEntropyVec (ratProbDist m alpha hα (wOf M) (hw_len M) (hw_den_pos M)) A - subsetEntropyVec P A| < δ := by
      rw [Filter.eventually_all]
      intro A
      have := (Metric.tendsto_atTop.mp (htend_H A)) δ hδ_pos
      filter_upwards [Filter.eventually_ge_atTop this.choose] with M hM
      simpa [Real.dist_eq] using this.choose_spec M hM
    obtain ⟨M, hM⟩ := hev_all.exists
    let weights := wOf M
    -- Choose prec ≥ 1 so alpha^m / prec < δ (note δ ≤ ε/8 and 4δ ≤ b - z'(univ))
    obtain ⟨prec, hprec_gt⟩ := exists_nat_gt ((alpha ^ m : ℝ) / δ)
    let prec1 := max 1 prec
    have hprec1 : 1 ≤ prec1 := le_max_left _ _
    have herr_lt_δ : (alpha ^ m : ℝ) / (prec1 : ℝ) < δ := by
      have hgt : (alpha ^ m : ℝ) / δ < (prec1 : ℝ) := lt_of_lt_of_le hprec_gt (by exact_mod_cast le_max_right 1 prec)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (prec1 : ℝ))]
      have := (div_lt_iff₀ hδ_pos).mp hgt
      linarith
    -- Verify intValid m bQ εQ alpha prec1 weights = true
    have hgetA : ∀ A : Finset (Fin m),
        (hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero =
          hApproxEntry m alpha prec1 weights (finsetToBitmask A) := fun A => by
      unfold hApproxVec
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [finsetToBitmask_lt A])]; simp
    have hdist_approx : ∀ A : Finset (Fin m),
        |(decodeRatVec m (hApproxVec m alpha prec1 weights) A : ℝ) -
          subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) A| ≤
          (alpha ^ m : ℝ) / (prec1 : ℝ) := fun A => by
      unfold decodeRatVec
      change |(ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ) - _| ≤ _
      rw [hgetA A]
      exact hApproxEntry_error m alpha prec1 hα hprec1 weights (hw_len M) (hw_den_pos M) A
    have htop_mask : finsetToBitmask (Finset.univ : Finset (Fin m)) = 2 ^ m - 1 :=
      finsetToBitmask_univ m
    have hvalid : intValid m bQ εQ alpha prec1 weights = true := by
      unfold intValid
      simp only [Bool.and_eq_true, decide_eq_true_eq, qrepLt_iff]
      refine ⟨⟨⟨⟨⟨hα, hprec1⟩, hw_len M⟩, hw_den_pos M⟩, ?_⟩, ?_⟩
      · rw [ratOfQRep_divPos _ _ (by rw [ratOfQRep_ofNat]; norm_num), ratOfQRep_ofNat]
        have h1 : (ratOfQRep (alpha ^ m, 0, prec1) : ℝ) = (alpha ^ m : ℝ) / (prec1 : ℝ) := by
          unfold ratOfQRep qrepDen; rw [Nat.max_eq_right hprec1]; push_cast; ring
        have hltR : (ratOfQRep (alpha ^ m, 0, prec1) : ℝ) < (ratOfQRep εQ : ℝ) / 8 := by
          rw [h1]; exact lt_of_lt_of_le herr_lt_δ (min_le_left _ _)
        exact_mod_cast hltR
      · rw [ratOfQRep_add]
        have h1 : (ratOfQRep (alpha ^ m, 0, prec1) : ℝ) = (alpha ^ m : ℝ) / (prec1 : ℝ) := by
          unfold ratOfQRep qrepDen; rw [Nat.max_eq_right hprec1]; push_cast; ring
        have hltR : (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (2 ^ m - 1) qrepZero) : ℝ) +
            (ratOfQRep (alpha ^ m, 0, prec1) : ℝ) < (ratOfQRep bQ : ℝ) := by
          rw [h1, ← htop_mask]
          have ha1 := (abs_le.mp (hdist_approx Finset.univ)).2
          have ha2 := (abs_lt.mp (hM Finset.univ)).2
          have ha3 := (abs_lt.mp (hh'_near Finset.univ)).1
          rw [hP_eq Finset.univ] at ha3
          have h4δ : 4 * δ ≤ (ratOfQRep bQ : ℝ) - z' Finset.univ := by
            have := min_le_right ((ratOfQRep εQ : ℝ) / 8) (((ratOfQRep bQ : ℝ) - z' Finset.univ) / 4)
            linarith
          change (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask Finset.univ) qrepZero) : ℝ) -
              subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) Finset.univ ≤
              (alpha ^ m : ℝ) / (prec1 : ℝ) at ha1
          linarith
        exact_mod_cast hltR
    let k := Encodable.encode (alpha, prec1, weights)
    refine ⟨k, ((hApproxVec m alpha prec1 weights).tail, qrepDivPos (qrepMul (qrepOfNat 3) εQ) (qrepOfNat 4)), ?_, ?_⟩
    · unfold intBoxesAt
      apply List.mem_map.mpr
      refine ⟨hApproxVec m alpha prec1 weights, ?_, rfl⟩
      unfold intCentersAt
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
      simp [k, Encodable.encodek, hvalid]
    · intro j
      dsimp only [decodeQBox]
      rw [hrad]
      let A := ((nonemptySubsetsEquivExec m).symm j).1
      have hAne := ((nonemptySubsetsEquivExec m).symm j).2
      have hxj : x j = z A := by simp [z, A, liftCoordExec, hAne]
      have hmask_pos : 0 < finsetToBitmask A := by
        have hne : finsetToBitmask A ≠ 0 := fun h =>
          Finset.nonempty_iff_ne_empty.mp hAne ((finsetToBitmask_eq_zero_iff A).mp h)
        omega
      have hj_eq : j.1 = finsetToBitmask A - 1 := by
        have := (nonemptySubsetsEquivExec m).apply_symm_apply j
        exact (congrArg Fin.val this).symm
      have htail : (hApproxVec m alpha prec1 weights).tail.getD j.1 qrepZero =
          (hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero := by
        rw [hj_eq]
        cases hv : hApproxVec m alpha prec1 weights with
        | nil => simp
        | cons hd tl =>
          simp only [List.tail_cons]
          have hsub : finsetToBitmask A = (finsetToBitmask A - 1) + 1 := by omega
          conv_rhs => rw [hsub]
          simp [List.getD_eq_getElem?_getD]
      rw [hxj, htail]
      have h1 := hzz' A
      have h2 := hh'_near A; rw [hP_eq A] at h2
      have h3 : |subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) A -
          subsetEntropyVec P A| < δ := hM A
      have h4 := hdist_approx A
      have hδ_le : δ ≤ (ratOfQRep εQ : ℝ) / 8 := min_le_left _ _
      change |(ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ) -
          subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) A| ≤
          (alpha ^ m : ℝ) / (prec1 : ℝ) at h4
      have htri : |z A - (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ)| ≤
          |z A - z' A| + |z' A - subsetEntropyVec P A| +
          |subsetEntropyVec P A - subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) A| +
          |subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) A -
            (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ)| := by
        have h12 := abs_add_le (z A - z' A) (z' A - subsetEntropyVec P A)
        have h34 := abs_add_le
          (subsetEntropyVec P A - subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) A)
          (subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) A -
            (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ))
        have hall := abs_add_le (z A - subsetEntropyVec P A)
          (subsetEntropyVec P A - (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ))
        have he1 : (z A - z' A) + (z' A - subsetEntropyVec P A) = z A - subsetEntropyVec P A := by ring
        have he2 : (subsetEntropyVec P A - subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) A) +
            (subsetEntropyVec (ratProbDist m alpha hα weights (hw_len M) (hw_den_pos M)) A -
              (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ)) =
            subsetEntropyVec P A - (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ) := by ring
        have he3 : (z A - subsetEntropyVec P A) +
            (subsetEntropyVec P A - (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ)) =
            z A - (ratOfQRep ((hApproxVec m alpha prec1 weights).getD (finsetToBitmask A) qrepZero) : ℝ) := by ring
        rw [he1] at h12; rw [he2] at h34; rw [he3] at hall
        linarith
      rw [abs_sub_comm] at h3
      rw [abs_sub_comm] at h4
      linarith

/-! ## 4. Computable Dovetailing Step, Termination, and Total `Computable` Oracle -/

/-- Stage-`t` dovetailing step: returns `some (intCentersAt m bQ εQ t)` as soon as
`gridCoverTestQRep` certifies that `extBoxesAt ++ intBoxesAt` covers `[0, bQ]^{2^m - 1}`
(or `some []` immediately at `t = 0` on invalid inputs so `rfindOpt` is total). -/
def dovetailStep (code : ℕ → ℕ → Bool) (p : ℕ × QRep × QRep) (t : ℕ) : Option (List (List QRep)) :=
  if !(decide (1 ≤ p.1) && qrepLt qrepZero p.2.1 && qrepLt qrepZero p.2.2) then
    some []
  else
    let exts := extBoxesAt code p.1 t
    let ints := intBoxesAt p.1 p.2.1 p.2.2 t
    if gridCoverTestQRep (2 ^ p.1 - 1) p.2.1 (exts ++ ints) then
      some (intCentersAt p.1 p.2.1 p.2.2 t)
    else
      none

private lemma comp_bool_and_c : Computable₂ (fun a b : Bool => a && b) :=
  (Computable.cond Computable.fst Computable.snd (Computable.const false)).of_eq fun p => by
    cases p.1 <;> rfl

private lemma comp_bool_not_c : Computable (fun b : Bool => !b) :=
  (Computable.cond Computable.id (Computable.const false) (Computable.const true)).of_eq fun b => by
    cases b <;> rfl

private lemma comp_nat_le_c : Computable₂ (fun a b : ℕ => decide (a ≤ b)) := by
  have h1 : Computable (fun p : ℕ × ℕ => Nat.casesOn (motive := fun _ => Bool) (p.1 - p.2) true (fun _ => false)) :=
    Computable.nat_casesOn (f := fun p : ℕ × ℕ => p.1 - p.2) (g := fun _ => true) (h := fun _ _ => false)
      Primrec.nat_sub.to_comp (Computable.const true) (Computable.const false).to₂
  exact h1.of_eq fun p => by
    by_cases h : p.1 ≤ p.2
    · have h0 : p.1 - p.2 = 0 := Nat.sub_eq_zero_of_le h
      simp [h, h0]
    · have hpos : 0 < p.1 - p.2 := Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [h, hk]

private lemma computable_dovetailValid :
    Computable (fun p : ℕ × QRep × QRep => decide (1 ≤ p.1) && qrepLt qrepZero p.2.1 && qrepLt qrepZero p.2.2) :=
  comp_bool_and_c.comp
    (comp_bool_and_c.comp
      (comp_nat_le_c.comp (Computable.const 1) Computable.fst)
      (computable_qrepLt.comp (Computable.const qrepZero) (Computable.fst.comp Computable.snd)))
    (computable_qrepLt.comp (Computable.const qrepZero) (Computable.snd.comp Computable.snd))

private lemma computable_dovetailGrid_gen
    (gct : ℕ × QRep × List QBox → Bool) (hgct : Computable gct)
    (eb : ℕ → ℕ → List QBox) (heb : Computable₂ eb)
    (ib : (ℕ × QRep × QRep) × ℕ → List QBox) (hib : Computable ib) :
    Computable (fun q : (ℕ × QRep × QRep) × ℕ =>
      gct (2 ^ q.1.1 - 1, q.1.2.1, eb q.1.1 q.2 ++ ib q)) :=
  hgct.comp
    (Computable.pair
      (Primrec.nat_sub.to_comp.comp (computable_nat_pow2.comp (Computable.fst.comp Computable.fst)) (Computable.const 1))
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.list_append.comp (heb.comp (Computable.fst.comp Computable.fst) Computable.snd) hib)))

private lemma computable_dovetailGrid {code : ℕ → ℕ → Bool} (hcode : Computable₂ code) :
    Computable (fun q : (ℕ × QRep × QRep) × ℕ =>
      gridCoverTestQRep (2 ^ q.1.1 - 1) q.1.2.1 (extBoxesAt code q.1.1 q.2 ++ intBoxesAt q.1.1 q.1.2.1 q.1.2.2 q.2)) :=
  computable_dovetailGrid_gen
    (fun p => gridCoverTestQRep p.1 p.2.1 p.2.2) computable_gridCoverTestQRep
    (extBoxesAt code) (computable_extBoxesAt hcode)
    (fun q => intBoxesAt q.1.1 q.1.2.1 q.1.2.2 q.2) computable_intBoxesAt

lemma computable_dovetailStep {code : ℕ → ℕ → Bool} (hcode : Computable₂ code) :
    Computable₂ (dovetailStep code) := by
  have hinvalid : Computable (fun q : (ℕ × QRep × QRep) × ℕ =>
      !(decide (1 ≤ q.1.1) && qrepLt qrepZero q.1.2.1 && qrepLt qrepZero q.1.2.2)) :=
    comp_bool_not_c.comp (computable_dovetailValid.comp Computable.fst)
  have hbranch : Computable (fun q : (ℕ × QRep × QRep) × ℕ =>
      if gridCoverTestQRep (2 ^ q.1.1 - 1) q.1.2.1 (extBoxesAt code q.1.1 q.2 ++ intBoxesAt q.1.1 q.1.2.1 q.1.2.2 q.2) then
        some (intCentersAt q.1.1 q.1.2.1 q.1.2.2 q.2)
      else none) :=
    (Computable.cond (computable_dovetailGrid hcode)
      (Computable.option_some.comp computable_intCentersAt)
      (Computable.const (none : Option (List (List QRep))))).of_eq fun q => by
        cases gridCoverTestQRep (2 ^ q.1.1 - 1) q.1.2.1 (extBoxesAt code q.1.1 q.2 ++ intBoxesAt q.1.1 q.1.2.1 q.1.2.2 q.2) <;> rfl
  exact (Computable.cond hinvalid (Computable.const (some ([] : List (List QRep)))) hbranch).of_eq fun q => by
    unfold dovetailStep
    cases !(decide (1 ≤ q.1.1) && qrepLt qrepZero q.1.2.1 && qrepLt qrepZero q.1.2.2) <;> rfl

/-- **Termination of `dovetailStep`:** for every input `p = (m, bQ, εQ)`, there exists a finite
stage `T` at which `dovetailStep code p T` returns `some F`. -/
theorem dovetailStep_terminates {code : ℕ → ℕ → Bool}
    (hcode_iff : ∀ (a : ℕ) (M : FiniteMatroid a),
      (∃ j : ℕ, code (encodeMatroid ⟨a, M⟩) j = true) ↔ ¬ M.IsAlmostEntropic)
    (hMatus : MatusFreeExpansion) (p : ℕ × QRep × QRep) :
    ∃ t : ℕ, ∃ F : List (List QRep), dovetailStep code p t = some F := by
  classical
  rcases p with ⟨m, bQ, εQ⟩
  by_cases hvalid : (decide (1 ≤ m) && qrepLt qrepZero bQ && qrepLt qrepZero εQ) = true
  · have hv := hvalid
    simp only [Bool.and_eq_true, decide_eq_true_eq, qrepLt_iff] at hv
    obtain ⟨⟨hm, hb0⟩, hε0⟩ := hv
    have hb : 0 < ratOfQRep bQ := by simpa [ratOfQRep, qrepZero, qrepDen] using hb0
    have hε : 0 < ratOfQRep εQ := by simpa [ratOfQRep, qrepZero, qrepDen] using hε0
    -- Every x ∈ [0, bQ]^{2^m - 1} is covered at some stage t by either extBoxesAt or intBoxesAt
    let N := 2 ^ m - 1
    let Q_b : Set (Fin N → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (ratOfQRep bQ : ℝ)
    have hQb_compact : IsCompact Q_b := isCompact_univ_pi fun _ => isCompact_Icc
    let Appears : Set QBox := { qb | ∃ t : ℕ, qb ∈ extBoxesAt code m t ++ intBoxesAt m bQ εQ t }
    have hbox_open : ∀ qb : QBox, IsOpen { x : Fin N → ℝ | memRatBoxReal x (decodeQBox N qb) } := by
      intro qb
      have heq : { x : Fin N → ℝ | memRatBoxReal x (decodeQBox N qb) } =
          Set.pi Set.univ (fun j => Set.Ioo ((ratOfQRep (qb.1.getD j.1 qrepZero) : ℝ) - (ratOfQRep qb.2 : ℝ))
            ((ratOfQRep (qb.1.getD j.1 qrepZero) : ℝ) + (ratOfQRep qb.2 : ℝ))) := by
        ext x; simp only [Set.mem_setOf_eq, memRatBoxReal, decodeQBox, Set.mem_pi, Set.mem_univ,
          true_implies, Set.mem_Ioo, abs_lt]
        constructor <;> intro h j <;> constructor <;> linarith [(h j).1, (h j).2]
      rw [heq]
      exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hcover : Q_b ⊆ ⋃ qb ∈ Appears, { x : Fin N → ℝ | memRatBoxReal x (decodeQBox N qb) } := by
      intro x hxQ
      by_cases hxK : InAlmostEntropicCone m (liftCoordExec m x)
      · have hslice : liftCoordExec m x ∈ KmSlice m (ratOfQRep bQ : ℝ) := by
          refine ⟨hxK, ?_⟩
          have hmne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          simp only [liftCoordExec, hmne, ↓reduceDIte]
          exact (hxQ (nonemptySubsetsEquivExec m ⟨Finset.univ, hmne⟩) (Set.mem_univ _)).2
        obtain ⟨t, qb, hqb, hmem⟩ := intBoxesAt_complete m hm bQ εQ hb hε x hslice
        exact Set.mem_biUnion ⟨t, List.mem_append_right _ hqb⟩ hmem
      · obtain ⟨t, qb, hqb, hmem⟩ := extBoxesAt_complete hcode_iff hMatus m x hxK
        exact Set.mem_biUnion ⟨t, List.mem_append_left _ hqb⟩ hmem
    obtain ⟨tSet, ht_sub, ht_fin, ht_cover⟩ := hQb_compact.elim_finite_subcover_image
      (fun qb _ => hbox_open qb) hcover
    -- Take T = max stage over all qb ∈ tSet
    let tFin : Finset QBox := ht_fin.toFinset
    let stageOf : QBox → ℕ := fun qb =>
      if h : qb ∈ Appears then h.choose else 0
    let T : ℕ := tFin.sup stageOf
    have hgrid : gridCoverTestQRep N bQ (extBoxesAt code m T ++ intBoxesAt m bQ εQ T) = true := by
      rw [gridCoverTestQRep_iff N bQ hb]
      intro x hx
      have hmem_u := ht_cover (fun j _ => hx j)
      rcases Set.mem_iUnion₂.mp hmem_u with ⟨qb, hqb_tSet, hqb_x⟩
      have hqb_tFin : qb ∈ tFin := ht_fin.mem_toFinset.mpr hqb_tSet
      have hqb_app : qb ∈ Appears := ht_sub hqb_tSet
      have hle_T : stageOf qb ≤ T := Finset.le_sup (f := stageOf) hqb_tFin
      have hmem_st : qb ∈ extBoxesAt code m (stageOf qb) ++ intBoxesAt m bQ εQ (stageOf qb) := by
        simp only [stageOf, hqb_app, ↓reduceDIte]
        exact hqb_app.choose_spec
      refine ⟨qb, ?_, hqb_x⟩
      rw [List.mem_append] at hmem_st ⊢
      rcases hmem_st with he | hi
      · exact Or.inl (extBoxesAt_mono code m hle_T qb he)
      · exact Or.inr (intBoxesAt_mono m bQ εQ hle_T qb hi)
    refine ⟨T, intCentersAt m bQ εQ T, ?_⟩
    unfold dovetailStep
    simp [hvalid, N, hgrid]
  · refine ⟨0, [], ?_⟩
    unfold dovetailStep
    have hf : (decide (1 ≤ m) && qrepLt qrepZero bQ && qrepLt qrepZero εQ) = false :=
      Bool.eq_false_iff.mpr hvalid
    simp [hf]

/-- Total computable dovetailing search function `ℕ × QRep × QRep → List (List QRep)`. -/
noncomputable def kt102_dovetailCode (code : ℕ → ℕ → Bool)
    (hcode_iff : ∀ (a : ℕ) (M : FiniteMatroid a),
      (∃ j : ℕ, code (encodeMatroid ⟨a, M⟩) j = true) ↔ ¬ M.IsAlmostEntropic)
    (hMatus : MatusFreeExpansion) (p : ℕ × QRep × QRep) : List (List QRep) :=
  (Nat.rfindOpt (dovetailStep code p)).get <| by
    rw [Nat.rfindOpt_dom]
    obtain ⟨t, F, ht⟩ := dovetailStep_terminates hcode_iff hMatus p
    exact ⟨t, F, by simp [ht]⟩

theorem computable_kt102_dovetailCode {code : ℕ → ℕ → Bool}
    (hcode : Computable₂ code)
    (hcode_iff : ∀ (a : ℕ) (M : FiniteMatroid a),
      (∃ j : ℕ, code (encodeMatroid ⟨a, M⟩) j = true) ↔ ¬ M.IsAlmostEntropic)
    (hMatus : MatusFreeExpansion) :
    Computable (kt102_dovetailCode code hcode_iff hMatus) :=
  Partrec.of_eq_tot (Partrec.rfindOpt (computable_dovetailStep hcode)) fun p =>
    Part.get_mem _

/-- **Soundness of `kt102_dovetailCode`:** for every valid `(m, bQ, εQ)`, the returned list `F`
is nonempty, certified by `gridCoverTestQRep`, and satisfies `hausdorffDist F (KmSlice m b) < ε`. -/
theorem kt102_dovetailCode_spec {code : ℕ → ℕ → Bool}
    (hcode_iff : ∀ (a : ℕ) (M : FiniteMatroid a),
      (∃ j : ℕ, code (encodeMatroid ⟨a, M⟩) j = true) ↔ ¬ M.IsAlmostEntropic)
    (hMatus : MatusFreeExpansion)
    (m : ℕ) (hm : 1 ≤ m) (bQ εQ : QRep) (hb : 0 < ratOfQRep bQ) (hε : 0 < ratOfQRep εQ) :
    let F := kt102_dovetailCode code hcode_iff hMatus (m, bQ, εQ)
    F ≠ [] ∧
    (∃ t : ℕ, F = intCentersAt m bQ εQ t ∧
      gridCoverTestQRep (2 ^ m - 1) bQ (extBoxesAt code m t ++ intBoxesAt m bQ εQ t) = true) ∧
    hausdorffDist (↑((F.map (decodeRatVec m)).toFinset.image (fun q A => (q A : ℝ))))
      (KmSlice m (ratOfQRep bQ : ℝ)) < (ratOfQRep εQ : ℝ) := by
  classical
  set F := kt102_dovetailCode code hcode_iff hMatus (m, bQ, εQ)
  have hmem : F ∈ Nat.rfindOpt (dovetailStep code (m, bQ, εQ)) := Part.get_mem _
  obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hmem
  have hvalid : (decide (1 ≤ m) && qrepLt qrepZero bQ && qrepLt qrepZero εQ) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, qrepLt_iff]
    exact ⟨⟨hm, by simpa [ratOfQRep, qrepZero, qrepDen] using hb⟩,
      by simpa [ratOfQRep, qrepZero, qrepDen] using hε⟩
  have hstep : dovetailStep code (m, bQ, εQ) t = some F := by simpa using ht
  unfold dovetailStep at hstep
  dsimp only at hstep
  rw [hvalid] at hstep
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  split_ifs at hstep with hgrid
  · have hFeq : F = intCentersAt m bQ εQ t := (Option.some.inj hstep).symm
    have hFne : F ≠ [] := hFeq ▸ intCentersAt_nonempty m bQ εQ t
    refine ⟨hFne, ⟨t, hFeq, hgrid⟩, ?_⟩
    -- Prove hausdorffDist < ε
    have hbR : (0 : ℝ) < (ratOfQRep bQ : ℝ) := by exact_mod_cast hb
    have hεR : (0 : ℝ) < (ratOfQRep εQ : ℝ) := by exact_mod_cast hε
    let Fset : Finset (Finset (Fin m) → ℚ) := (F.map (decodeRatVec m)).toFinset
    have hFset_ne : Fset.Nonempty := by
      rcases List.exists_cons_of_ne_nil hFne with ⟨hd, tl, hhd⟩
      exact ⟨decodeRatVec m hd, List.mem_toFinset.mpr (by simp [hhd])⟩
    unfold hausdorffDist
    apply max_lt
    · -- Part A: sup_{q ∈ Fset} distInf q K_m(b) ≤ ε/4 < ε
      have hsupA : sSup { d : ℝ | ∃ y ∈ (↑(Fset.image (fun q A => (q A : ℝ))) : Set (Finset (Fin m) → ℝ)),
          d = distInf y (KmSlice m (ratOfQRep bQ : ℝ)) } ≤ (ratOfQRep εQ : ℝ) / 4 := by
        refine csSup_le ?_ ?_
        · obtain ⟨q₀, hq₀⟩ := hFset_ne
          exact ⟨_, fun A => (q₀ A : ℝ), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩), rfl⟩
        · rintro _ ⟨y, hy, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨hVec, hhVec, rfl⟩
          rw [hFeq] at hhVec
          obtain ⟨z, hzK, hdist⟩ := (intCentersAt_sound m bQ εQ hb hε t hVec hhVec).2
          have hle : distInf (fun A => (decodeRatVec m hVec A : ℝ)) (KmSlice m (ratOfQRep bQ : ℝ)) ≤
              supDist (fun A => (decodeRatVec m hVec A : ℝ)) z :=
            csInf_le ⟨0, fun _ ⟨_, _, heq⟩ => heq ▸ supDist_nonneg _ _⟩ ⟨z, hzK, rfl⟩
          linarith
      linarith
    · -- Part B: sup_{z ∈ K_m(b)} distInf z Fset ≤ 3ε/4 < ε
      have hKm_ne : (KmSlice m (ratOfQRep bQ : ℝ)).Nonempty :=
        ⟨fun _ => 0, fun δ hδ => ⟨fun _ => 0, zero_isEntropic m, fun _ => by simpa using hδ⟩, hbR.le⟩
      have hsupB : sSup { d : ℝ | ∃ z ∈ KmSlice m (ratOfQRep bQ : ℝ),
          d = distInf z (↑(Fset.image (fun q A => (q A : ℝ))) : Set (Finset (Fin m) → ℝ)) } ≤
          3 * (ratOfQRep εQ : ℝ) / 4 := by
        refine csSup_le ?_ ?_
        · obtain ⟨z₀, hz₀⟩ := hKm_ne; exact ⟨_, z₀, hz₀, rfl⟩
        · rintro _ ⟨z, hzK, rfl⟩
          have hz_poly := almostEntropic_isPolymatroid hzK.1
          have hz_bd : ∀ j : Fin (2 ^ m - 1), 0 ≤ projCoordExec m z j ∧ projCoordExec m z j ≤ (ratOfQRep bQ : ℝ) := by
            intro j
            unfold projCoordExec
            exact ⟨hz_poly.1 ▸ hz_poly.2.1 ∅ _ (Finset.empty_subset _),
              le_trans (hz_poly.2.1 _ Finset.univ (Finset.subset_univ _)) hzK.2⟩
          obtain ⟨qb, hqb_mem, hqb_z⟩ := (gridCoverTestQRep_iff (2 ^ m - 1) bQ hb _).mp hgrid (projCoordExec m z) hz_bd
          rw [List.mem_append] at hqb_mem
          rcases hqb_mem with hqb_ext | hqb_int
          · exfalso
            have hlift : liftCoordExec m (projCoordExec m z) = z := liftCoordExec_projCoordExec hz_poly.1
            exact extBoxesAt_sound hcode_iff hMatus m t qb hqb_ext (projCoordExec m z) hqb_z (hlift.symm ▸ hzK.1)
          · obtain ⟨hVec, hhVec, hbound⟩ := intBoxesAt_sound m bQ εQ hb hε t qb hqb_int
            have hlift : liftCoordExec m (projCoordExec m z) = z := liftCoordExec_projCoordExec hz_poly.1
            have hdist : supDist z (fun A => (decodeRatVec m hVec A : ℝ)) ≤ 3 * (ratOfQRep εQ : ℝ) / 4 := by
              rw [supDist_le_iff]; intro A
              have := hbound (projCoordExec m z) hqb_z A
              rw [hlift] at this; exact this.le
            have hqF : decodeRatVec m hVec ∈ Fset :=
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨hVec, hFeq.symm ▸ hhVec, rfl⟩)
            have hle : distInf z (↑(Fset.image (fun q A => (q A : ℝ))) : Set (Finset (Fin m) → ℝ)) ≤
                supDist z (fun A => (decodeRatVec m hVec A : ℝ)) :=
              csInf_le ⟨0, fun _ ⟨_, _, heq⟩ => heq ▸ supDist_nonneg _ _⟩
                ⟨fun A => (decodeRatVec m hVec A : ℝ), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hqF, rfl⟩), rfl⟩
            linarith
      linarith
end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
