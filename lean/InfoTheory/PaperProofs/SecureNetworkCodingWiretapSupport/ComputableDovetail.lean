import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableEncodings
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.CitedInputs
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.GridCover
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.InteriorShadow

/-!
# Computable Dovetailing Primitives for Theorem 3 `(4) ⇒ (3)`

Provides 100% computable (with formal `Computable` proofs) primitives for the dovetailed
exterior/interior rational box-covering search in Theorem 3 `(4) ⇒ (3)`:
1. `negPLogPApprox`: elementary integer-power rational approximation of `-p log₂ p` to within `1/prec`.
2. `gridCoverTestQRep`: `QRep`-level computable coordinate-grid box-covering test (no sorting needed),
   proved equivalent to `∀ x ∈ [0, b]^N, ∃ box ∈ boxes, memRatBoxReal x box` via `lemma3_grid_cover`.
3. `ratNonMemCode`: computable rational non-membership semidecider for `K_m` calling a
   `Computable` `(KT-10.2)` oracle `code : ℕ → ℕ → Bool` on the free expansion `M_g`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge CitedInputs

/-! ## 1. Elementary Integer-Power Rational Approximation of `-p log₂ p` -/

/-- `Computable` natural exponentiation `a ^ b`. -/
lemma computable_nat_pow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have h : Computable (fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * p.1) p.2) :=
    Computable.nat_rec Computable.snd (Computable.const 1)
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.fst)).to₂
  refine h.of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ k ih => simp [pow_succ, ih]

private lemma computable_nat_le_d : Computable₂ (fun a b : ℕ => decide (a ≤ b)) := by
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

private lemma computable_bool_and_d : Computable₂ (fun a b : Bool => a && b) :=
  (Computable.cond Computable.fst Computable.snd (Computable.const false)).of_eq fun p => by
    cases p.1 <;> rfl

/-- Smallest `k ≤ prec * den` with `den ^ prec ≤ num ^ prec * 2 ^ (k + 1)`.
For `1 ≤ num ≤ den` and `1 ≤ prec`, satisfies `k / prec ≤ -log₂(num / den) ≤ (k + 1) / prec`. -/
def log2InvApprox (num den prec : ℕ) : ℕ :=
  ((List.range (prec * den + 1)).filter
    (fun k => decide (den ^ prec ≤ num ^ prec * 2 ^ (k + 1)))).headD 0

/-- Rational approximation of `negPLogP (num / den)` to within `1 / prec`. -/
def negPLogPApprox (num den prec : ℕ) : QRep :=
  if num = 0 then qrepZero
  else (num * log2InvApprox num den prec, 0, den * max 1 prec)

lemma computable_log2InvApprox :
    Computable (fun p : ℕ × ℕ × ℕ => log2InvApprox p.1 p.2.1 p.2.2) := by
  unfold log2InvApprox
  have hhead : Computable (fun l : List ℕ => l.headD 0) :=
    (Computable.option_casesOn Primrec.list_head?.to_comp (Computable.const 0) Computable.snd.to₂).of_eq fun l => by
      cases l <;> rfl
  have hrange : Computable (fun p : ℕ × ℕ × ℕ => List.range (p.2.2 * p.2.1 + 1)) :=
    Primrec.list_range.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd))
        (Computable.const 1))
  have hfilt : Computable (fun p : ℕ × ℕ × ℕ =>
      (List.range (p.2.2 * p.2.1 + 1)).filter
        (fun k => decide (p.2.1 ^ p.2.2 ≤ p.1 ^ p.2.2 * 2 ^ (k + 1)))) :=
    comp_list_filter hrange
      (computable_nat_le_d.comp
        (computable_nat_pow.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))
        (Primrec.nat_mul.to_comp.comp
          (computable_nat_pow.comp (Computable.fst.comp Computable.fst)
            (Computable.snd.comp (Computable.snd.comp Computable.fst)))
          (computable_nat_pow.comp (Computable.const 2)
            (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1))))).to₂
  exact hhead.comp hfilt

lemma computable_negPLogPApprox :
    Computable (fun p : ℕ × ℕ × ℕ => negPLogPApprox p.1 p.2.1 p.2.2) := by
  unfold negPLogPApprox
  have hmax1 : Computable (fun n : ℕ => max 1 n) :=
    (Computable.cond (computable_nat_le_d.comp (Computable.const 1) Computable.id)
      Computable.id (Computable.const 1)).of_eq fun n => by
        by_cases h : 1 ≤ n
        · simp [h]
        · have h0 : n = 0 := by omega
          simp [h0]
  have hzero : Computable (fun p : ℕ × ℕ × ℕ => decide (p.1 = 0)) :=
    (computable_nat_le_d.comp Computable.fst (Computable.const 0)).of_eq fun p => by
      congr 1; exact propext Nat.le_zero
  have hval : Computable (fun p : ℕ × ℕ × ℕ =>
      (p.1 * log2InvApprox p.1 p.2.1 p.2.2, 0, p.2.1 * max 1 p.2.2)) :=
    Computable.pair
      (Primrec.nat_mul.to_comp.comp Computable.fst computable_log2InvApprox)
      (Computable.pair (Computable.const 0)
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.snd)
          (hmax1.comp (Computable.snd.comp Computable.snd))))
  exact (Computable.cond hzero (Computable.const qrepZero) hval).of_eq fun p => by
    by_cases h : p.1 = 0 <;> simp [h]

lemma log2InvApprox_bounds {num den prec : ℕ} (hnum : 1 ≤ num) (hle : num ≤ den) (hprec : 1 ≤ prec) :
    let k := log2InvApprox num den prec
    num ^ prec * 2 ^ k ≤ den ^ prec ∧ den ^ prec ≤ num ^ prec * 2 ^ (k + 1) := by
  intro k
  have hden_le : den ≤ 2 ^ den := le_of_lt (Nat.lt_two_pow_self)
  have hex : prec * den ∈ (List.range (prec * den + 1)).filter
      (fun j => decide (den ^ prec ≤ num ^ prec * 2 ^ (j + 1))) := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, decide_eq_true ?_⟩
    have h1 : den ^ prec ≤ (2 ^ den) ^ prec := Nat.pow_le_pow_left hden_le prec
    have h2 : (2 ^ den) ^ prec = 2 ^ (prec * den) := by rw [← pow_mul, mul_comm]
    have h3 : 1 ≤ num ^ prec := Nat.one_le_pow prec num hnum
    have h4 : 2 ^ (prec * den) ≤ 2 ^ (prec * den + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc den ^ prec ≤ 2 ^ (prec * den) := h2 ▸ h1
      _ ≤ 2 ^ (prec * den + 1) := h4
      _ = 1 * 2 ^ (prec * den + 1) := (one_mul _).symm
      _ ≤ num ^ prec * 2 ^ (prec * den + 1) := Nat.mul_le_mul_right _ h3
  set L := (List.range (prec * den + 1)).filter
    (fun j => decide (den ^ prec ≤ num ^ prec * 2 ^ (j + 1)))
  have hL_ne : L ≠ [] := List.ne_nil_of_mem hex
  obtain ⟨hd, tl, hL_eq⟩ := List.exists_cons_of_ne_nil hL_ne
  have hk_eq : k = hd := by simp [k, log2InvApprox, L, hL_eq]
  rw [hk_eq]
  have hhd_mem : hd ∈ L := by rw [hL_eq]; exact List.mem_cons_self ..
  have hhd_spec := List.mem_filter.mp hhd_mem
  have hub : den ^ prec ≤ num ^ prec * 2 ^ (hd + 1) := of_decide_eq_true hhd_spec.2
  refine ⟨?_, hub⟩
  cases hd with
  | zero =>
    simp only [pow_zero, mul_one]
    exact Nat.pow_le_pow_left hle prec
  | succ m =>
    -- m < m + 1 = hd, and L is sorted (filter of range), so m ∉ L
    have hm_not : m ∉ L := by
      intro hm_mem
      have hsorted : L.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
      rw [hL_eq, List.pairwise_cons] at hsorted
      rw [hL_eq, List.mem_cons] at hm_mem
      rcases hm_mem with hEq | htl
      · omega
      · have := hsorted.1 m htl; omega
    have hm_range : m ∈ List.range (prec * den + 1) := by
      have := List.mem_range.mp hhd_spec.1
      exact List.mem_range.mpr (by omega)
    have hm_fail : ¬ den ^ prec ≤ num ^ prec * 2 ^ (m + 1) := by
      intro hok
      exact hm_not (List.mem_filter.mpr ⟨hm_range, decide_eq_true hok⟩)
    exact le_of_lt (Nat.lt_of_not_ge hm_fail)

lemma negPLogPApprox_error {num den prec : ℕ} (hle : num ≤ den) (hden : 1 ≤ den) (hprec : 1 ≤ prec) :
    |(ratOfQRep (negPLogPApprox num den prec) : ℝ) - negPLogP ((num : ℝ) / (den : ℝ))| ≤
      1 / (prec : ℝ) := by
  by_cases hnum0 : num = 0
  · subst hnum0
    simp [negPLogPApprox, qrepZero, ratOfQRep, qrepDen, negPLogP]
  · have hnum : 1 ≤ num := Nat.one_le_iff_ne_zero.mpr hnum0
    obtain ⟨hlb, hub⟩ := log2InvApprox_bounds hnum hle hprec
    set k := log2InvApprox num den prec
    have hp_pos : (0 : ℝ) < (num : ℝ) / (den : ℝ) := by positivity
    have hp_le1 : (num : ℝ) / (den : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hle
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hvalR : (ratOfQRep (negPLogPApprox num den prec) : ℝ) =
        ((num : ℝ) / (den : ℝ)) * ((k : ℝ) / (prec : ℝ)) := by
      simp only [negPLogPApprox, hnum0, ↓reduceIte, ratOfQRep, qrepDen]
      have hdp : max 1 (den * max 1 prec) = den * prec := by
        have h1 : max 1 prec = prec := Nat.max_eq_right hprec
        rw [h1]; exact Nat.max_eq_right (Nat.mul_pos hden hprec)
      rw [hdp]
      push_cast; ring
    have hneg_eq : negPLogP ((num : ℝ) / (den : ℝ)) =
        ((num : ℝ) / (den : ℝ)) * (Real.log ((den : ℝ) / (num : ℝ)) / Real.log 2) := by
      unfold negPLogP log2
      rw [if_neg (not_le.mpr hp_pos),
          Real.log_div (by positivity : (num : ℝ) ≠ 0) (by positivity : (den : ℝ) ≠ 0),
          Real.log_div (by positivity : (den : ℝ) ≠ 0) (by positivity : (num : ℝ) ≠ 0)]
      ring
    -- Show k / prec ≤ log(den/num) / log 2 ≤ (k + 1) / prec
    have hlbR : ((num : ℝ) ^ prec) * (2 : ℝ) ^ k ≤ (den : ℝ) ^ prec := by exact_mod_cast hlb
    have hubR : (den : ℝ) ^ prec ≤ ((num : ℝ) ^ prec) * (2 : ℝ) ^ (k + 1) := by exact_mod_cast hub
    have hlog_lb : (k : ℝ) * Real.log 2 ≤ (prec : ℝ) * Real.log ((den : ℝ) / (num : ℝ)) := by
      have h1 : (2 : ℝ) ^ k ≤ ((den : ℝ) / (num : ℝ)) ^ prec := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow, Real.log_pow] at h2
    have hlog_ub : (prec : ℝ) * Real.log ((den : ℝ) / (num : ℝ)) ≤ ((k : ℝ) + 1) * Real.log 2 := by
      have h1 : ((den : ℝ) / (num : ℝ)) ^ prec ≤ (2 : ℝ) ^ (k + 1) := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2; exact h2
    have hdiv_lb : (k : ℝ) / (prec : ℝ) ≤ Real.log ((den : ℝ) / (num : ℝ)) / Real.log 2 := by
      rw [div_le_div_iff₀ (by positivity) hlog2_pos]; linarith
    have hdiv_ub : Real.log ((den : ℝ) / (num : ℝ)) / Real.log 2 ≤ ((k : ℝ) + 1) / (prec : ℝ) := by
      rw [div_le_div_iff₀ hlog2_pos (by positivity)]; linarith
    rw [hvalR, hneg_eq]
    have hdiff : ((num : ℝ) / (den : ℝ)) * ((k : ℝ) / (prec : ℝ)) -
        ((num : ℝ) / (den : ℝ)) * (Real.log ((den : ℝ) / (num : ℝ)) / Real.log 2) =
        -((num : ℝ) / (den : ℝ)) * (Real.log ((den : ℝ) / (num : ℝ)) / Real.log 2 - (k : ℝ) / (prec : ℝ)) := by
      ring
    rw [hdiff, neg_mul, abs_neg, abs_mul, abs_of_pos hp_pos]
    have hnn : 0 ≤ Real.log ((den : ℝ) / (num : ℝ)) / Real.log 2 - (k : ℝ) / (prec : ℝ) := by linarith
    rw [abs_of_nonneg hnn]
    have hbd : Real.log ((den : ℝ) / (num : ℝ)) / Real.log 2 - (k : ℝ) / (prec : ℝ) ≤ 1 / (prec : ℝ) := by
      have : ((k : ℝ) + 1) / (prec : ℝ) - (k : ℝ) / (prec : ℝ) = 1 / (prec : ℝ) := by ring
      linarith
    calc ((num : ℝ) / (den : ℝ)) * (Real.log ((den : ℝ) / (num : ℝ)) / Real.log 2 - (k : ℝ) / (prec : ℝ))
        ≤ 1 * (1 / (prec : ℝ)) := mul_le_mul hp_le1 hbd hnn zero_le_one
      _ = 1 / (prec : ℝ) := one_mul _

/-! ## 2. Computable `QRep`-Level Grid Cover Test (No Sorting Needed) -/

/-- A `QRep`-represented open `ℓ_∞`-ball `(centerList, radius)`. -/
abbrev QBox := List QRep × QRep

/-- Decode a `QBox` to `RatBox N`. -/
def decodeQBox (N : ℕ) (qb : QBox) : RatBox N where
  center := fun j => ratOfQRep (qb.1.getD j.1 qrepZero)
  radius := ratOfQRep qb.2

/-- Computable `QRep` membership test `∀ j < N, |x[j] - box.center[j]| < box.radius`. -/
def memQBoxBool (N : ℕ) (x : List QRep) (qb : QBox) : Bool :=
  (List.range N).all fun j =>
    qrepLt (qrepAbs (qrepSub (x.getD j qrepZero) (qb.1.getD j qrepZero))) qb.2

/-- Unsorted endpoints in `[0, b]` for coordinate `j` induced by `boxes`. -/
def rawCoordEndpoints (b : QRep) (boxes : List QBox) (j : ℕ) : List QRep :=
  qrepZero :: b :: (boxes.flatMap (fun qb =>
    [qrepSub (qb.1.getD j qrepZero) qb.2, qrepAdd (qb.1.getD j qrepZero) qb.2])).filter
    (fun q => qrepLe qrepZero q && qrepLe q b)

/-- Representative coordinate values in `[0, b]`: all endpoints and all pairwise midpoints. -/
def rawCoordReps (b : QRep) (boxes : List QBox) (j : ℕ) : List QRep :=
  let eps := rawCoordEndpoints b boxes j
  eps ++ eps.flatMap (fun e₁ => eps.map (fun e₂ => qrepDivPos (qrepAdd e₁ e₂) (qrepOfNat 2)))

/-- Append each element of `reps` to each `ℕ`-encoded prefix in `acc`. -/
def qGridExtendCode (acc : List ℕ) (reps : List QRep) : List ℕ :=
  acc.flatMap (fun prefCode =>
    Option.casesOn (motive := fun _ => List ℕ) (Encodable.decode (α := List QRep) prefCode) []
      (fun pref => reps.map (fun q => Encodable.encode (pref ++ [q]))))

/-- Cartesian product of coordinate representative lists `0 .. N - 1`, with each point `ℕ`-encoded. -/
def qGridPointsCode (N : ℕ) (b : QRep) (boxes : List QBox) : List ℕ :=
  Nat.rec [Encodable.encode ([] : List QRep)]
    (fun j acc => qGridExtendCode acc (rawCoordReps b boxes j)) N

/-- Computable `QRep`-level grid cover test deciding `[0, b]^N ⊆ ⋃_{qb ∈ boxes} B_∞(qb)`. -/
def gridCoverTestQRep (N : ℕ) (b : QRep) (boxes : List QBox) : Bool :=
  (qGridPointsCode N b boxes).all fun xCode =>
    Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := List QRep) xCode) false
      (fun x => boxes.any (memQBoxBool N x))

lemma computable_qrepAbs : Computable qrepAbs := by
  unfold qrepAbs
  exact (Computable.cond
    (computable_nat_le_d.comp (Computable.fst.comp Computable.snd) Computable.fst)
    (Computable.pair (Primrec.nat_sub.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.pair (Computable.const 0) computable_qrepDen))
    (Computable.pair (Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.snd) Computable.fst)
      (Computable.pair (Computable.const 0) computable_qrepDen))).of_eq fun a => by
        by_cases h : a.2.1 ≤ a.1 <;> simp [h]

lemma computable_memQBoxBool :
    Computable (fun p : ℕ × List QRep × QBox => memQBoxBool p.1 p.2.1 p.2.2) := by
  unfold memQBoxBool
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) :=
    (Primrec.list_getD qrepZero).to_comp
  refine comp_list_all (Primrec.list_range.to_comp.comp Computable.fst) ?_
  exact (computable_qrepLt.comp
    (computable_qrepAbs.comp
      (computable_qrepSub.comp
        (hgetD.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        (hgetD.comp (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))) Computable.snd)))
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂

lemma computable_rawCoordEndpoints :
    Computable (fun p : QRep × List QBox × ℕ => rawCoordEndpoints p.1 p.2.1 p.2.2) := by
  unfold rawCoordEndpoints
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) :=
    (Primrec.list_getD qrepZero).to_comp
  have hflat : Computable (fun p : QRep × List QBox × ℕ =>
      p.2.1.flatMap (fun qb =>
        [qrepSub (qb.1.getD p.2.2 qrepZero) qb.2, qrepAdd (qb.1.getD p.2.2 qrepZero) qb.2])) :=
    comp_list_flatMap (Computable.fst.comp Computable.snd)
      (Computable.list_cons.comp
        (computable_qrepSub.comp
          (hgetD.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp (Computable.snd.comp Computable.fst)))
          (Computable.snd.comp Computable.snd))
        (Computable.list_cons.comp
          (computable_qrepAdd.comp
            (hgetD.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp (Computable.snd.comp Computable.fst)))
            (Computable.snd.comp Computable.snd))
          (Computable.const []))).to₂
  have hfilt : Computable (fun p : QRep × List QBox × ℕ =>
      (p.2.1.flatMap (fun qb =>
        [qrepSub (qb.1.getD p.2.2 qrepZero) qb.2, qrepAdd (qb.1.getD p.2.2 qrepZero) qb.2])).filter
        (fun q => qrepLe qrepZero q && qrepLe q p.1)) :=
    comp_list_filter hflat
      (computable_bool_and_d.comp
        (computable_qrepLe.comp (Computable.const qrepZero) Computable.snd)
        (computable_qrepLe.comp Computable.snd (Computable.fst.comp Computable.fst))).to₂
  exact Computable.list_cons.comp (Computable.const qrepZero)
    (Computable.list_cons.comp Computable.fst hfilt)

lemma computable_rawCoordReps :
    Computable (fun p : QRep × List QBox × ℕ => rawCoordReps p.1 p.2.1 p.2.2) := by
  unfold rawCoordReps
  have hmids : Computable (fun p : QRep × List QBox × ℕ =>
      (rawCoordEndpoints p.1 p.2.1 p.2.2).flatMap (fun e₁ =>
        (rawCoordEndpoints p.1 p.2.1 p.2.2).map (fun e₂ => qrepDivPos (qrepAdd e₁ e₂) (qrepOfNat 2)))) :=
    comp_list_flatMap computable_rawCoordEndpoints
      (comp_list_map (computable_rawCoordEndpoints.comp Computable.fst)
        (computable_qrepDivPos.comp
          (computable_qrepAdd.comp (Computable.snd.comp Computable.fst) Computable.snd)
          (Computable.const (qrepOfNat 2))).to₂).to₂
  exact Computable.list_append.comp computable_rawCoordEndpoints hmids

lemma computable_qGridExtendCode : Computable₂ qGridExtendCode := by
  unfold qGridExtendCode
  refine comp_list_flatMap Computable.fst ?_
  exact (Computable.option_casesOn (Computable.decode (α := List QRep) |>.comp Computable.snd)
    (Computable.const ([] : List ℕ))
    (comp_list_map (Computable.snd.comp (Computable.fst.comp Computable.fst))
      (Computable.encode.comp
        (Computable.list_append.comp (Computable.snd.comp Computable.fst)
          (Computable.list_cons.comp Computable.snd (Computable.const [])))).to₂).to₂).to₂

private def qGridPointsCodeAux (N : ℕ) (pCode : ℕ) : List ℕ :=
  Nat.rec [Encodable.encode ([] : List QRep)]
    (fun j acc =>
      Option.casesOn (motive := fun _ => List ℕ) (Encodable.decode (α := QRep × List QBox) pCode) []
        (fun p => qGridExtendCode acc (rawCoordReps p.1 p.2 j))) N

private lemma qGridPointsCodeAux_eq (N : ℕ) (b : QRep) (boxes : List QBox) :
    qGridPointsCodeAux N (Encodable.encode (b, boxes)) = qGridPointsCode N b boxes := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [qGridPointsCodeAux, qGridPointsCode, Encodable.encodek, ih]

private lemma computable_qGridPointsCodeAux : Computable₂ qGridPointsCodeAux := by
  unfold qGridPointsCodeAux
  have hdec : Computable (fun x : (ℕ × ℕ) × (ℕ × List ℕ) =>
      Encodable.decode (α := QRep × List QBox) x.1.2) :=
    Computable.decode.comp (Computable.snd.comp Computable.fst)
  have hsome : Computable₂ (fun (x : (ℕ × ℕ) × (ℕ × List ℕ)) (p : QRep × List QBox) =>
      qGridExtendCode x.2.2 (rawCoordReps p.1 p.2 x.2.1)) :=
    (Computable₂.comp computable_qGridExtendCode
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (computable_rawCoordReps.comp
        (Computable.pair (Computable.fst.comp Computable.snd)
          (Computable.pair (Computable.snd.comp Computable.snd)
            (Computable.fst.comp (Computable.snd.comp Computable.fst)))))).to₂
  have hstep : Computable₂ (fun (a : ℕ × ℕ) (q : ℕ × List ℕ) =>
      Option.casesOn (motive := fun _ => List ℕ) (Encodable.decode (α := QRep × List QBox) a.2) []
        (fun p => qGridExtendCode q.2 (rawCoordReps p.1 p.2 q.1))) :=
    (Computable.option_casesOn hdec (Computable.const ([] : List ℕ)) hsome).to₂
  exact (Computable.nat_rec Computable.fst
    (Computable.const [Encodable.encode ([] : List QRep)]) hstep).to₂

lemma computable_qGridPointsCode :
    Computable (fun p : ℕ × QRep × List QBox => qGridPointsCode p.1 p.2.1 p.2.2) :=
  (Computable₂.comp computable_qGridPointsCodeAux Computable.fst
    (Computable.encode.comp Computable.snd)).of_eq fun p => qGridPointsCodeAux_eq p.1 p.2.1 p.2.2

lemma computable_gridCoverTestQRep :
    Computable (fun p : ℕ × QRep × List QBox => gridCoverTestQRep p.1 p.2.1 p.2.2) := by
  unfold gridCoverTestQRep
  refine comp_list_all computable_qGridPointsCode ?_
  exact (Computable.option_casesOn (Computable.decode (α := List QRep) |>.comp Computable.snd)
    (Computable.const false)
    (comp_list_any (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      (computable_memQBoxBool.comp
        (Computable.pair (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))).to₂).to₂).to₂

lemma mem_qGridPointsCode {N : ℕ} {b : QRep} {boxes : List QBox} {xCode : ℕ} :
    xCode ∈ qGridPointsCode N b boxes ↔
      ∃ x : List QRep, xCode = Encodable.encode x ∧ x.length = N ∧
        ∀ j : Fin N, x.getD j.1 qrepZero ∈ rawCoordReps b boxes j.1 := by
  unfold qGridPointsCode
  induction N generalizing xCode with
  | zero =>
    change xCode ∈ ([Encodable.encode ([] : List QRep)] : List ℕ) ↔ _
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl, fun j => Fin.elim0 j⟩
    · rintro ⟨x, rfl, hl, _⟩; rw [List.eq_nil_of_length_eq_zero hl]
  | succ k ih =>
    dsimp only
    unfold qGridExtendCode
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨prefCode, hpref, hmem⟩
      obtain ⟨pref, rfl, hlen, hall⟩ := ih.mp hpref
      simp only [Encodable.encodek, List.mem_map] at hmem
      rcases hmem with ⟨q, hq, rfl⟩
      refine ⟨pref ++ [q], rfl, by simp [hlen], fun j => ?_⟩
      by_cases hj : j.1 < k
      · have hget : (pref ++ [q]).getD j.1 qrepZero = pref.getD j.1 qrepZero := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j.1 < pref.length)]
        rw [hget]; exact hall ⟨j.1, hj⟩
      · have hjeq : j.1 = k := by omega
        have hget : (pref ++ [q]).getD j.1 qrepZero = q := by
          rw [hjeq, List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]; rfl
        rw [hget, hjeq]; exact hq
    · rintro ⟨x, rfl, hlen, hall⟩
      have hne : x ≠ [] := fun h => by subst h; simp at hlen
      let pref := x.dropLast
      let q := x.getLast hne
      have hx_eq : pref ++ [q] = x := List.dropLast_append_getLast hne
      have hplen : pref.length = k := by simp [pref, hlen]
      refine ⟨Encodable.encode pref, ih.mpr ⟨pref, rfl, hplen, fun j => ?_⟩, ?_⟩
      · have hget : pref.getD j.1 qrepZero = x.getD j.1 qrepZero := by
          rw [← hx_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : j.1 < pref.length)]
        rw [hget]; exact hall ⟨j.1, by omega⟩
      · simp only [Encodable.encodek, List.mem_map]
        refine ⟨q, ?_, by rw [hx_eq]⟩
        have hget : q = x.getD k qrepZero := by
          rw [← hx_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right hplen.le, hplen, Nat.sub_self]; rfl
        rw [hget]; exact hall ⟨k, by omega⟩

/-- **Exact equivalence of `gridCoverTestQRep` with covering `[0, b]^N` by open `ℓ_∞`-balls.** -/
theorem gridCoverTestQRep_iff (N : ℕ) (b : QRep) (hb : 0 < ratOfQRep b) (boxes : List QBox) :
    gridCoverTestQRep N b boxes = true ↔
      ∀ x : Fin N → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ (ratOfQRep b : ℝ)) →
        ∃ qb ∈ boxes, memRatBoxReal x (decodeQBox N qb) := by
  have hb_nn : 0 ≤ ratOfQRep b := hb.le
  have hmem_iff : ∀ (x : List QRep) (qb : QBox),
      memQBoxBool N x qb = true ↔
        memRatBoxReal (fun j : Fin N => (ratOfQRep (x.getD j.1 qrepZero) : ℝ)) (decodeQBox N qb) := by
    intro x qb
    unfold memQBoxBool memRatBoxReal decodeQBox
    simp only [List.all_eq_true, List.mem_range, qrepLt_iff, ratOfQRep_abs, ratOfQRep_sub]
    constructor
    · intro h j; exact_mod_cast h j.1 j.2
    · intro h j hj; exact_mod_cast h ⟨j, hj⟩
  constructor
  · intro htest
    -- Show gridCoverTest N (ratOfQRep b) (boxes.map (decodeQBox N)) = true, then apply lemma3_grid_cover!
    have hgrid : gridCoverTest N (ratOfQRep b) (boxes.map (decodeQBox N)) = true := by
      unfold gridCoverTest
      rw [List.all_eq_true]
      intro x hx
      rw [mem_gridPoints] at hx
      -- For each j : Fin N, lift x j ∈ coordReps to an equal-valued q j ∈ rawCoordReps
      have hlift : ∀ j : Fin N, ∃ q ∈ rawCoordReps b boxes j.1, ratOfQRep q = x j := by
        intro j
        have hxj := hx j
        unfold coordReps at hxj
        have hend : ∀ r ∈ coordEndpoints (ratOfQRep b) (boxes.map (decodeQBox N)) j,
            ∃ q ∈ rawCoordEndpoints b boxes j.1, ratOfQRep q = r := by
          intro r hr
          unfold coordEndpoints at hr
          rw [List.mem_dedup, List.mem_mergeSort] at hr
          simp only [List.mem_cons, List.mem_filter, List.mem_flatMap, List.mem_map,
            decide_eq_true_eq] at hr
          rcases hr with rfl | rfl | ⟨⟨_, ⟨qb, hqb, rfl⟩, hmem2⟩, hr0, hrb⟩
          · exact ⟨qrepZero, List.mem_cons_self .., by simp [ratOfQRep, qrepZero, qrepDen]⟩
          · exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, decodeQBox] at hmem2
            rcases hmem2 with rfl | rfl
            · refine ⟨qrepSub (qb.1.getD j.1 qrepZero) qb.2, ?_, ratOfQRep_sub _ _⟩
              unfold rawCoordEndpoints
              apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
              rw [List.mem_filter]
              refine ⟨List.mem_flatMap.mpr ⟨qb, hqb, List.mem_cons_self ..⟩, ?_⟩
              rw [Bool.and_eq_true, qrepLe_iff, qrepLe_iff, ratOfQRep_sub]
              exact ⟨by simpa [ratOfQRep, qrepZero, qrepDen] using hr0, hrb⟩
            · refine ⟨qrepAdd (qb.1.getD j.1 qrepZero) qb.2, ?_, ratOfQRep_add _ _⟩
              unfold rawCoordEndpoints
              apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
              rw [List.mem_filter]
              refine ⟨List.mem_flatMap.mpr ⟨qb, hqb, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, ?_⟩
              rw [Bool.and_eq_true, qrepLe_iff, qrepLe_iff, ratOfQRep_add]
              exact ⟨by simpa [ratOfQRep, qrepZero, qrepDen] using hr0, hrb⟩
        rw [List.mem_append] at hxj
        rcases hxj with he | hmid
        · obtain ⟨q, hq, hqeq⟩ := hend (x j) he
          exact ⟨q, List.mem_append_left _ hq, hqeq⟩
        · rcases List.mem_map.mp hmid with ⟨⟨r₁, r₂⟩, hzip, hmidEq⟩
          have hr1 : r₁ ∈ coordEndpoints (ratOfQRep b) (boxes.map (decodeQBox N)) j :=
            (List.of_mem_zip hzip).1
          have hr2 : r₂ ∈ coordEndpoints (ratOfQRep b) (boxes.map (decodeQBox N)) j :=
            List.mem_of_mem_tail (List.of_mem_zip hzip).2
          obtain ⟨q₁, hq1, hq1eq⟩ := hend r₁ hr1
          obtain ⟨q₂, hq2, hq2eq⟩ := hend r₂ hr2
          refine ⟨qrepDivPos (qrepAdd q₁ q₂) (qrepOfNat 2),
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨q₁, hq1, List.mem_map.mpr ⟨q₂, hq2, rfl⟩⟩), ?_⟩
          rw [ratOfQRep_divPos _ _ (by simp [ratOfQRep_ofNat]), ratOfQRep_add, ratOfQRep_ofNat,
              hq1eq, hq2eq, ← hmidEq]; norm_num
      let xQ : List QRep := (List.finRange N).map fun j => (hlift j).choose
      have hxQ_get : ∀ j : Fin N, xQ.getD j.1 qrepZero = (hlift j).choose := by
        intro j
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [xQ])]
        simp [xQ]
      have hxQ_mem : Encodable.encode xQ ∈ qGridPointsCode N b boxes := by
        rw [mem_qGridPointsCode]
        refine ⟨xQ, rfl, by simp [xQ], fun j => ?_⟩
        rw [hxQ_get j]
        exact (hlift j).choose_spec.1
      have hcov := List.all_eq_true.mp htest (Encodable.encode xQ) hxQ_mem
      simp only [Encodable.encodek] at hcov
      rcases List.any_eq_true.mp hcov with ⟨qb, hqb, hqb_mem⟩
      rw [List.any_eq_true]
      refine ⟨decodeQBox N qb, List.mem_map.mpr ⟨qb, hqb, rfl⟩, ?_⟩
      rw [memRatBoxBool_eq_true]
      have hreal := (hmem_iff xQ qb).mp hqb_mem
      convert hreal using 1
      funext j
      rw [hxQ_get j, (hlift j).choose_spec.2]
    intro x hx
    obtain ⟨box, hbox_mem, hbox_x⟩ := (lemma3_grid_cover N (ratOfQRep b) hb (boxes.map (decodeQBox N))).mp hgrid x hx
    rcases List.mem_map.mp hbox_mem with ⟨qb, hqb, rfl⟩
    exact ⟨qb, hqb, hbox_x⟩
  · intro hcov
    unfold gridCoverTestQRep
    rw [List.all_eq_true]
    intro xCode hx
    obtain ⟨x, rfl, _, hall⟩ := mem_qGridPointsCode.mp hx
    simp only [Encodable.encodek]
    have hbd : ∀ j : Fin N, (0 : ℝ) ≤ (ratOfQRep (x.getD j.1 qrepZero) : ℝ) ∧
        (ratOfQRep (x.getD j.1 qrepZero) : ℝ) ≤ (ratOfQRep b : ℝ) := by
      intro j
      have hrep := hall j
      have hend_bd : ∀ q ∈ rawCoordEndpoints b boxes j.1, 0 ≤ ratOfQRep q ∧ ratOfQRep q ≤ ratOfQRep b := by
        intro q hq
        unfold rawCoordEndpoints at hq
        simp only [List.mem_cons, List.mem_filter, Bool.and_eq_true, qrepLe_iff] at hq
        rcases hq with rfl | rfl | ⟨_, h0, hle⟩
        · exact ⟨by simp [ratOfQRep, qrepZero, qrepDen], by simpa [ratOfQRep, qrepZero, qrepDen] using hb_nn⟩
        · exact ⟨hb_nn, le_rfl⟩
        · exact ⟨by simpa [ratOfQRep, qrepZero, qrepDen] using h0, hle⟩
      unfold rawCoordReps at hrep
      rw [List.mem_append] at hrep
      rcases hrep with he | hmid
      · exact_mod_cast hend_bd _ he
      · rcases List.mem_flatMap.mp hmid with ⟨e₁, he1, hmap⟩
        rcases List.mem_map.mp hmap with ⟨e₂, he2, hmidEq⟩
        have h1 := hend_bd e₁ he1
        have h2 := hend_bd e₂ he2
        rw [← hmidEq]
        have hval : ratOfQRep (qrepDivPos (qrepAdd e₁ e₂) (qrepOfNat 2)) = (ratOfQRep e₁ + ratOfQRep e₂) / 2 := by
          rw [ratOfQRep_divPos _ _ (by simp [ratOfQRep_ofNat]), ratOfQRep_add, ratOfQRep_ofNat]; norm_num
        rw [hval]
        exact_mod_cast (show 0 ≤ (ratOfQRep e₁ + ratOfQRep e₂) / 2 ∧
            (ratOfQRep e₁ + ratOfQRep e₂) / 2 ≤ ratOfQRep b by constructor <;> linarith)
    obtain ⟨qb, hqb, hqb_x⟩ := hcov (fun j => (ratOfQRep (x.getD j.1 qrepZero) : ℝ)) hbd
    exact List.any_eq_true.mpr ⟨qb, hqb, (hmem_iff x qb).mpr hqb_x⟩

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
