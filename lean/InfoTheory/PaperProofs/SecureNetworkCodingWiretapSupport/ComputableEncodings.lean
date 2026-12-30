import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Model
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

/-!
# Canonical `ℕ`-Encodings, Rational Primrec Arithmetic, and `WiretapDAG` Isomorphism

Provides canonical, 100% computable encodings into `ℕ` (without `Finset.toList` or `Classical.choice`)
for rationals (`QRep = ℤ × ℕ`), subsets of `Fin m` (bitmasks `< 2^m`), rational set functions
`Finset (Fin m) → ℚ`, finite matroids `FiniteMatroid a`, and wiretap networks `WiretapDAG`.
Also establishes `WiretapDAG.Iso` invariance of `weakSecrecyCap`, `perfectSecrecyCap`, and `IsSimple`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge

/-! ## 1. Computable Helper Combinators -/

section CompHelpers

variable {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

/-- `Computable` version of `List.foldl` via `Computable.nat_rec` on list length. -/
theorem comp_list_foldl {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun acc b => h a (acc, b)) (g a) := by
  have hstep : Computable fun a =>
      Nat.rec (motive := fun _ => σ) (g a)
        (fun i acc => Option.casesOn ((f a)[i]?) acc (fun b => h a (acc, b)))
        (f a).length := by
    have hrec := Computable.nat_rec (Computable.list_length.comp hf) hg
      (h := fun a (p : ℕ × σ) => Option.casesOn ((f a)[p.1]?) p.2 (fun b => h a (p.2, b)))
      (Computable.option_casesOn
        (Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
        (hh.comp (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)).to₂)
    exact hrec
  refine hstep.of_eq fun a => ?_
  suffices ∀ (L : List β) (init : σ),
      Nat.rec (motive := fun _ => σ) init
        (fun i acc => Option.casesOn (L[i]?) acc (fun b => h a (acc, b))) L.length =
      L.foldl (fun acc b => h a (acc, b)) init from this (f a) (g a)
  intro L
  induction L using List.reverseRecOn with
  | nil => intro init; rfl
  | append_singleton l x ih =>
    intro init
    rw [List.length_append, List.length_singleton, List.foldl_concat]
    dsimp only
    have hget : (l ++ [x])[l.length]? = some x := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    rw [hget]
    congr 1
    have hprefix : ∀ (k : ℕ), k ≤ l.length →
        Nat.rec (motive := fun _ => σ) init
          (fun i acc => Option.casesOn ((l ++ [x])[i]?) acc (fun b => h a (acc, b))) k =
        Nat.rec (motive := fun _ => σ) init
          (fun i acc => Option.casesOn (l[i]?) acc (fun b => h a (acc, b))) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k' ihk =>
        dsimp only
        rw [ihk (Nat.le_of_succ_le hk), List.getElem?_append_left (Nat.lt_of_succ_le hk)]
    rw [hprefix l.length le_rfl, ih init]

/-- `Computable` version of `List.map`. -/
theorem comp_list_map {f : α → List β} {g : α → β → σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have hrev := Computable.list_reverse.comp (comp_list_foldl hf (Computable.const ([] : List σ))
    (Computable.list_cons.comp (hg.comp Computable.fst (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd)).to₂)
  refine hrev.of_eq fun a => ?_
  suffices ∀ (L : List β) (acc : List σ),
      (L.foldl (fun r b => g a b :: r) acc).reverse = acc.reverse ++ L.map (g a) by
    simpa using this (f a) []
  intro L
  induction L with
  | nil => intro acc; simp
  | cons b bs ih => intro acc; simp [ih, List.append_assoc]

/-- `Computable` version of `List.filter`. -/
theorem comp_list_filter {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).filter (p a) := by
  have hrev := Computable.list_reverse.comp (comp_list_foldl hf (Computable.const ([] : List β))
    (Computable.cond (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
      (Computable.list_cons.comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd))
      (Computable.fst.comp Computable.snd)).to₂)
  refine hrev.of_eq fun a => ?_
  suffices ∀ (L : List β) (acc : List β),
      (L.foldl (fun r b => cond (p a b) (b :: r) r) acc).reverse = acc.reverse ++ L.filter (p a) by
    simpa using this (f a) []
  intro L
  induction L with
  | nil => intro acc; simp
  | cons b bs ih =>
    intro acc
    simp only [List.foldl_cons, List.filter_cons]
    cases hpb : p a b
    · simpa [hpb] using ih acc
    · simpa [hpb, List.append_assoc] using ih (b :: acc)

/-- `Computable` version of `List.any`. -/
theorem comp_list_any {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).any (p a) := by
  have hfold := comp_list_foldl hf (Computable.const false)
    (Computable.cond (Computable.fst.comp Computable.snd) (Computable.const true)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd))).to₂
  refine hfold.of_eq fun a => ?_
  suffices ∀ (L : List β) (acc : Bool),
      L.foldl (fun r b => cond r true (p a b)) acc = (acc || L.any (p a)) by
    simpa using this (f a) false
  intro L
  induction L with
  | nil => intro acc; simp
  | cons b bs ih =>
    intro acc
    simp only [List.foldl_cons, List.any_cons, ih]
    cases acc <;> cases p a b <;> rfl

/-- `Computable` version of `List.all`. -/
theorem comp_list_all {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).all (p a) := by
  have hfold := comp_list_foldl hf (Computable.const true)
    (Computable.cond (Computable.fst.comp Computable.snd)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd)) (Computable.const false)).to₂
  refine hfold.of_eq fun a => ?_
  suffices ∀ (L : List β) (acc : Bool),
      L.foldl (fun r b => cond r (p a b) false) acc = (acc && L.all (p a)) by
    simpa using this (f a) true
  intro L
  induction L with
  | nil => intro acc; simp
  | cons b bs ih =>
    intro acc
    simp only [List.foldl_cons, List.all_cons, ih]
    cases acc <;> cases p a b <;> rfl

/-- `Computable` version of `List.flatMap`. -/
theorem comp_list_flatMap {f : α → List β} {g : α → β → List σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).flatMap (g a) := by
  have hfold := comp_list_foldl hf (Computable.const ([] : List σ))
    (Computable.list_append.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd))).to₂
  refine hfold.of_eq fun a => ?_
  suffices ∀ (L : List β) (acc : List σ),
      L.foldl (fun r b => r ++ g a b) acc = acc ++ L.flatMap (g a) by
    simpa using this (f a) []
  intro L
  induction L with
  | nil => intro acc; simp
  | cons b bs ih => intro acc; simp [ih, List.append_assoc]

end CompHelpers

/-! ## 2. Rational Triple Representation `QRep = ℕ × ℕ × ℕ` -/

/-- Unreduced rational representation `(pos, neg, den)` interpreted as `(pos - neg) / max 1 den`. -/
abbrev QRep := ℕ × ℕ × ℕ

/-- Denominator clamped to `≥ 1`. -/
def qrepDen (p : QRep) : ℕ := max 1 p.2.2

lemma qrepDen_pos (p : QRep) : 0 < qrepDen p := by
  unfold qrepDen; omega

/-- Canonical `QRep` of a rational `q : ℚ`. -/
def qrepOfRat (q : ℚ) : QRep := (q.num.toNat, (-q.num).toNat, q.den)

/-- Value of a `QRep` in `ℚ`. -/
def ratOfQRep (p : QRep) : ℚ := ((p.1 : ℚ) - (p.2.1 : ℚ)) / (qrepDen p : ℚ)

lemma ratOfQRep_qrepOfRat (q : ℚ) : ratOfQRep (qrepOfRat q) = q := by
  unfold ratOfQRep qrepOfRat qrepDen
  have h1 : max 1 q.den = q.den := Nat.max_eq_right q.pos
  rw [h1]
  have hnum : ((q.num.toNat : ℚ) - ((-q.num).toNat : ℚ)) = (q.num : ℚ) := by
    rcases le_total (0 : ℤ) q.num with hnn | hnp
    · have h1 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnn
      have h2 : (-q.num).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      rw [h2]; simp only [Nat.cast_zero, sub_zero]; exact_mod_cast h1
    · have h1 : q.num.toNat = 0 := Int.toNat_eq_zero.mpr hnp
      have h2 : ((-q.num).toNat : ℤ) = -q.num := Int.toNat_of_nonneg (by omega)
      rw [h1]; simp only [Nat.cast_zero, zero_sub]
      have h2Q : ((-q.num).toNat : ℚ) = -(q.num : ℚ) := by exact_mod_cast h2
      linarith
  rw [hnum]
  exact Rat.num_div_den q

/-- Canonical encoding of a rational `q : ℚ` into `ℕ`. -/
def encodeRat (q : ℚ) : ℕ := Encodable.encode (qrepOfRat q)

/-- Canonical decoding of `ℕ` to `ℚ`. -/
def decodeRat (n : ℕ) : ℚ :=
  ratOfQRep ((Encodable.decode (α := QRep) n).getD (0, 0, 1))

lemma decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := by
  unfold decodeRat encodeRat
  rw [Encodable.encodek]
  exact ratOfQRep_qrepOfRat q

def qrepZero : QRep := (0, 0, 1)
def qrepOfNat (n : ℕ) : QRep := (n, 0, 1)
def qrepAdd (a b : QRep) : QRep :=
  (a.1 * qrepDen b + b.1 * qrepDen a, a.2.1 * qrepDen b + b.2.1 * qrepDen a, qrepDen a * qrepDen b)
def qrepSub (a b : QRep) : QRep :=
  (a.1 * qrepDen b + b.2.1 * qrepDen a, a.2.1 * qrepDen b + b.1 * qrepDen a, qrepDen a * qrepDen b)
def qrepMul (a b : QRep) : QRep :=
  (a.1 * b.1 + a.2.1 * b.2.1, a.1 * b.2.1 + a.2.1 * b.1, qrepDen a * qrepDen b)
def qrepNeg (a : QRep) : QRep := (a.2.1, a.1, qrepDen a)
def qrepAbs (a : QRep) : QRep :=
  if a.2.1 ≤ a.1 then (a.1 - a.2.1, 0, qrepDen a) else (a.2.1 - a.1, 0, qrepDen a)
def qrepLt (a b : QRep) : Bool :=
  decide (a.1 * qrepDen b + b.2.1 * qrepDen a < b.1 * qrepDen a + a.2.1 * qrepDen b)
def qrepLe (a b : QRep) : Bool :=
  decide (a.1 * qrepDen b + b.2.1 * qrepDen a ≤ b.1 * qrepDen a + a.2.1 * qrepDen b)
def qrepMax (a b : QRep) : QRep := if qrepLe a b then b else a
def qrepMin (a b : QRep) : QRep := if qrepLe a b then a else b
/-- Positive rational division `a / b` (valid when `0 < ratOfQRep b`, i.e., `b.2.1 < b.1`). -/
def qrepDivPos (a b : QRep) : QRep :=
  (a.1 * qrepDen b, a.2.1 * qrepDen b, qrepDen a * (b.1 - b.2.1))

lemma ratOfQRep_ofNat (n : ℕ) : ratOfQRep (qrepOfNat n) = (n : ℚ) := by
  simp [ratOfQRep, qrepOfNat, qrepDen]

lemma ratOfQRep_add (a b : QRep) : ratOfQRep (qrepAdd a b) = ratOfQRep a + ratOfQRep b := by
  unfold ratOfQRep qrepAdd
  have ha : 0 < qrepDen a := qrepDen_pos a
  have hb : 0 < qrepDen b := qrepDen_pos b
  have hab : qrepDen (a.1 * qrepDen b + b.1 * qrepDen a,
      a.2.1 * qrepDen b + b.2.1 * qrepDen a, qrepDen a * qrepDen b) = qrepDen a * qrepDen b := by
    unfold qrepDen; exact Nat.max_eq_right (Nat.mul_pos ha hb)
  rw [hab]
  have haQ : (qrepDen a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbQ : (qrepDen b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp; ring

lemma ratOfQRep_sub (a b : QRep) : ratOfQRep (qrepSub a b) = ratOfQRep a - ratOfQRep b := by
  unfold ratOfQRep qrepSub
  have ha : 0 < qrepDen a := qrepDen_pos a
  have hb : 0 < qrepDen b := qrepDen_pos b
  have hab : qrepDen (a.1 * qrepDen b + b.2.1 * qrepDen a,
      a.2.1 * qrepDen b + b.1 * qrepDen a, qrepDen a * qrepDen b) = qrepDen a * qrepDen b := by
    unfold qrepDen; exact Nat.max_eq_right (Nat.mul_pos ha hb)
  rw [hab]
  have haQ : (qrepDen a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbQ : (qrepDen b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp; ring

lemma ratOfQRep_mul (a b : QRep) : ratOfQRep (qrepMul a b) = ratOfQRep a * ratOfQRep b := by
  unfold ratOfQRep qrepMul
  have ha : 0 < qrepDen a := qrepDen_pos a
  have hb : 0 < qrepDen b := qrepDen_pos b
  have hab : qrepDen (a.1 * b.1 + a.2.1 * b.2.1,
      a.1 * b.2.1 + a.2.1 * b.1, qrepDen a * qrepDen b) = qrepDen a * qrepDen b := by
    unfold qrepDen; exact Nat.max_eq_right (Nat.mul_pos ha hb)
  rw [hab]
  push_cast; ring

lemma ratOfQRep_divPos (a b : QRep) (hb : 0 < ratOfQRep b) :
    ratOfQRep (qrepDivPos a b) = ratOfQRep a / ratOfQRep b := by
  have hbden : (0 : ℚ) < (qrepDen b : ℚ) := Nat.cast_pos.mpr (qrepDen_pos b)
  have hbnum : (0 : ℚ) < (b.1 : ℚ) - (b.2.1 : ℚ) := (div_pos_iff_of_pos_right hbden).mp hb
  have hblt : b.2.1 < b.1 := by
    have : (b.2.1 : ℚ) < (b.1 : ℚ) := by linarith
    exact_mod_cast this
  have hsubQ : ((b.1 - b.2.1 : ℕ) : ℚ) = (b.1 : ℚ) - (b.2.1 : ℚ) := by
    rw [Nat.cast_sub hblt.le]
  unfold ratOfQRep qrepDivPos
  have ha : 0 < qrepDen a := qrepDen_pos a
  have hab : qrepDen (a.1 * qrepDen b, a.2.1 * qrepDen b, qrepDen a * (b.1 - b.2.1)) =
      qrepDen a * (b.1 - b.2.1) := by
    unfold qrepDen; exact Nat.max_eq_right (Nat.mul_pos ha (Nat.sub_pos_of_lt hblt))
  rw [hab]
  have haQ : (qrepDen a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbQ : (qrepDen b : ℚ) ≠ 0 := hbden.ne'
  have hbnQ : (b.1 : ℚ) - (b.2.1 : ℚ) ≠ 0 := hbnum.ne'
  push_cast; rw [hsubQ]; field_simp

lemma qrepLt_iff (a b : QRep) : qrepLt a b = true ↔ ratOfQRep a < ratOfQRep b := by
  unfold qrepLt ratOfQRep
  have ha : (0 : ℚ) < (qrepDen a : ℚ) := Nat.cast_pos.mpr (qrepDen_pos a)
  have hb : (0 : ℚ) < (qrepDen b : ℚ) := Nat.cast_pos.mpr (qrepDen_pos b)
  simp only [decide_eq_true_eq]
  rw [div_lt_div_iff₀ ha hb]
  constructor
  · intro h
    have hQ : ((a.1 * qrepDen b + b.2.1 * qrepDen a : ℕ) : ℚ) <
        ((b.1 * qrepDen a + a.2.1 * qrepDen b : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hQ; linarith
  · intro h
    have hQ : ((a.1 * qrepDen b + b.2.1 * qrepDen a : ℕ) : ℚ) <
        ((b.1 * qrepDen a + a.2.1 * qrepDen b : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast hQ

lemma qrepLe_iff (a b : QRep) : qrepLe a b = true ↔ ratOfQRep a ≤ ratOfQRep b := by
  unfold qrepLe ratOfQRep
  have ha : (0 : ℚ) < (qrepDen a : ℚ) := Nat.cast_pos.mpr (qrepDen_pos a)
  have hb : (0 : ℚ) < (qrepDen b : ℚ) := Nat.cast_pos.mpr (qrepDen_pos b)
  simp only [decide_eq_true_eq]
  rw [div_le_div_iff₀ ha hb]
  constructor
  · intro h
    have hQ : ((a.1 * qrepDen b + b.2.1 * qrepDen a : ℕ) : ℚ) ≤
        ((b.1 * qrepDen a + a.2.1 * qrepDen b : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hQ; linarith
  · intro h
    have hQ : ((a.1 * qrepDen b + b.2.1 * qrepDen a : ℕ) : ℚ) ≤
        ((b.1 * qrepDen a + a.2.1 * qrepDen b : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast hQ

lemma ratOfQRep_max (a b : QRep) : ratOfQRep (qrepMax a b) = max (ratOfQRep a) (ratOfQRep b) := by
  unfold qrepMax
  by_cases h : qrepLe a b = true
  · rw [if_pos h, max_eq_right ((qrepLe_iff a b).mp h)]
  · rw [if_neg h]
    have hnot : ¬ ratOfQRep a ≤ ratOfQRep b := fun hle => h ((qrepLe_iff a b).mpr hle)
    rw [max_eq_left (le_of_not_ge hnot)]

lemma ratOfQRep_min (a b : QRep) : ratOfQRep (qrepMin a b) = min (ratOfQRep a) (ratOfQRep b) := by
  unfold qrepMin
  by_cases h : qrepLe a b = true
  · rw [if_pos h, min_eq_left ((qrepLe_iff a b).mp h)]
  · rw [if_neg h]
    have hnot : ¬ ratOfQRep a ≤ ratOfQRep b := fun hle => h ((qrepLe_iff a b).mpr hle)
    rw [min_eq_right (le_of_not_ge hnot)]

lemma ratOfQRep_abs (a : QRep) : ratOfQRep (qrepAbs a) = |ratOfQRep a| := by
  unfold ratOfQRep qrepAbs
  have ha : 0 < qrepDen a := qrepDen_pos a
  have haQ : (0 : ℚ) < (qrepDen a : ℚ) := Nat.cast_pos.mpr ha
  split_ifs with h
  · have hd : qrepDen (a.1 - a.2.1, 0, qrepDen a) = qrepDen a := by
      unfold qrepDen; exact Nat.max_eq_right ha
    rw [hd, Nat.cast_sub h, Nat.cast_zero, sub_zero, abs_div, abs_of_pos haQ, abs_of_nonneg]
    have : (a.2.1 : ℚ) ≤ (a.1 : ℚ) := by exact_mod_cast h
    linarith
  · have hlt : a.1 ≤ a.2.1 := by omega
    have hd : qrepDen (a.2.1 - a.1, 0, qrepDen a) = qrepDen a := by
      unfold qrepDen; exact Nat.max_eq_right ha
    rw [hd, Nat.cast_sub hlt, Nat.cast_zero, sub_zero, abs_div, abs_of_pos haQ, abs_of_nonpos]
    · ring
    · have : (a.1 : ℚ) ≤ (a.2.1 : ℚ) := by exact_mod_cast hlt
      linarith

-- Computability of QRep operations (pure Nat arithmetic!)
private lemma comp_nat_le : Computable₂ (fun a b : ℕ => decide (a ≤ b)) := by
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

private lemma comp_nat_lt : Computable₂ (fun a b : ℕ => decide (a < b)) := by
  have h1 : Computable (fun p : ℕ × ℕ => decide (p.1 + 1 ≤ p.2)) :=
    comp_nat_le.comp (Primrec.succ.to_comp.comp Computable.fst) Computable.snd
  exact h1.of_eq fun _ => rfl

lemma computable_qrepDen : Computable qrepDen := by
  unfold qrepDen
  have h1 : Computable (fun p : QRep => cond (decide (1 ≤ p.2.2)) p.2.2 1) :=
    Computable.cond (comp_nat_le.comp (Computable.const 1) (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd) (Computable.const 1)
  exact h1.of_eq fun p => by
    by_cases h : 1 ≤ p.2.2
    · simp [h]
    · have h0 : p.2.2 = 0 := by omega
      simp [h, h0]

lemma computable_qrepAdd : Computable₂ qrepAdd := by
  unfold qrepAdd
  have hp : Computable (fun x : QRep × QRep => x.1.1 * qrepDen x.2 + x.2.1 * qrepDen x.1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.fst) (computable_qrepDen.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.snd) (computable_qrepDen.comp Computable.fst))
  have hm : Computable (fun x : QRep × QRep => x.1.2.1 * qrepDen x.2 + x.2.2.1 * qrepDen x.1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (computable_qrepDen.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (computable_qrepDen.comp Computable.fst))
  have hd : Computable (fun x : QRep × QRep => qrepDen x.1 * qrepDen x.2) :=
    Primrec.nat_mul.to_comp.comp (computable_qrepDen.comp Computable.fst) (computable_qrepDen.comp Computable.snd)
  exact Computable.pair hp (Computable.pair hm hd)

lemma computable_qrepSub : Computable₂ qrepSub := by
  unfold qrepSub
  have hp : Computable (fun x : QRep × QRep => x.1.1 * qrepDen x.2 + x.2.2.1 * qrepDen x.1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.fst) (computable_qrepDen.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (computable_qrepDen.comp Computable.fst))
  have hm : Computable (fun x : QRep × QRep => x.1.2.1 * qrepDen x.2 + x.2.1 * qrepDen x.1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (computable_qrepDen.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.snd) (computable_qrepDen.comp Computable.fst))
  have hd : Computable (fun x : QRep × QRep => qrepDen x.1 * qrepDen x.2) :=
    Primrec.nat_mul.to_comp.comp (computable_qrepDen.comp Computable.fst) (computable_qrepDen.comp Computable.snd)
  exact Computable.pair hp (Computable.pair hm hd)

lemma computable_qrepMul : Computable₂ qrepMul := by
  unfold qrepMul
  have hp : Computable (fun x : QRep × QRep => x.1.1 * x.2.1 + x.1.2.1 * x.2.2.1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  have hm : Computable (fun x : QRep × QRep => x.1.1 * x.2.2.1 + x.1.2.1 * x.2.1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp (Computable.snd.comp Computable.snd)))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
  have hd : Computable (fun x : QRep × QRep => qrepDen x.1 * qrepDen x.2) :=
    Primrec.nat_mul.to_comp.comp (computable_qrepDen.comp Computable.fst) (computable_qrepDen.comp Computable.snd)
  exact Computable.pair hp (Computable.pair hm hd)

lemma computable_qrepLt : Computable₂ qrepLt := by
  unfold qrepLt
  exact comp_nat_lt.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.fst) (computable_qrepDen.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (computable_qrepDen.comp Computable.fst)))
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.snd) (computable_qrepDen.comp Computable.fst))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (computable_qrepDen.comp Computable.snd)))

lemma computable_qrepLe : Computable₂ qrepLe := by
  unfold qrepLe
  exact comp_nat_le.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.fst) (computable_qrepDen.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (computable_qrepDen.comp Computable.fst)))
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.snd) (computable_qrepDen.comp Computable.fst))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (computable_qrepDen.comp Computable.snd)))

lemma computable_qrepMax : Computable₂ qrepMax :=
  (Computable.cond computable_qrepLe Computable.snd Computable.fst).of_eq fun p => by
    unfold qrepMax; cases qrepLe p.1 p.2 <;> rfl

lemma computable_qrepMin : Computable₂ qrepMin :=
  (Computable.cond computable_qrepLe Computable.fst Computable.snd).of_eq fun p => by
    unfold qrepMin; cases qrepLe p.1 p.2 <;> rfl

lemma computable_qrepDivPos : Computable₂ qrepDivPos := by
  unfold qrepDivPos
  exact Computable.pair
    (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.fst) (computable_qrepDen.comp Computable.snd))
    (Computable.pair
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (computable_qrepDen.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (computable_qrepDen.comp Computable.fst)
        (Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.snd)
          (Computable.fst.comp (Computable.snd.comp Computable.snd)))))

/-! ## 3. Bitmask Encoding of `Finset (Fin m)` -/

/-- Canonical bitmask `< 2^m` of a subset `S ⊆ Fin m`. -/
def finsetToBitmask {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.1

/-- Subset of `Fin m` decoded from a bitmask `mask : ℕ`. -/
def bitmaskToFinset (m : ℕ) (mask : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => mask.testBit i.1)

private lemma testBit_two_pow_add_of_false {a n : ℕ} (hn : n.testBit a = false) (k : ℕ) :
    (2 ^ a + n).testBit k = (decide (k = a) || n.testBit k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq] at hn ⊢
  have hn0 : n / 2 ^ a % 2 = 0 := by
    have : n / 2 ^ a % 2 ≠ 1 := by simpa using hn
    omega
  rcases lt_trichotomy k a with hka | rfl | hak
  · have hpow : 2 ^ a = 2 ^ k * 2 ^ (a - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hka.le]
    have hdiv : (2 ^ a + n) / 2 ^ k = 2 ^ (a - k) + n / 2 ^ k := by
      rw [hpow, Nat.mul_add_div (by positivity)]
    have heven : 2 ^ (a - k) % 2 = 0 := by
      have h1 : 1 ≤ a - k := by omega
      have h2 : 2 ^ (a - k) = 2 * 2 ^ (a - k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      rw [h2]; omega
    have hne : k ≠ a := hka.ne
    simp only [hne, decide_false, Bool.false_or, hdiv]
    congr 1; rw [Nat.add_mod, heven]; simp
  · have hdiv : (2 ^ k + n) / 2 ^ k = 1 + n / 2 ^ k := by
      rw [Nat.add_div_left _ (by positivity)]; omega
    simp only [decide_true, Bool.true_or, hdiv]
    have : (1 + n / 2 ^ k) % 2 = 1 := by omega
    simp [this]
  · have hne : k ≠ a := hak.ne'
    simp only [hne, decide_false, Bool.false_or]
    have hrem_lt : 2 ^ a + n % 2 ^ k < 2 ^ k := by
      set r := n % 2 ^ k
      have hr_lt : r < 2 ^ k := Nat.mod_lt _ (by positivity)
      have hpow : 2 ^ k = 2 ^ a * 2 ^ (k - a) := by
        rw [← pow_add, Nat.add_sub_cancel' hak.le]
      have hr_div : r / 2 ^ a % 2 = 0 := by
        have h1 : n = n / 2 ^ k * 2 ^ k + r := (Nat.div_add_mod' n (2 ^ k)).symm
        have h2 : n / 2 ^ a = n / 2 ^ k * 2 ^ (k - a) + r / 2 ^ a := by
          have h1' : n = 2 ^ a * (n / 2 ^ k * 2 ^ (k - a)) + r := by
            calc n = n / 2 ^ k * (2 ^ a * 2 ^ (k - a)) + r := by rw [← hpow]; exact h1
              _ = 2 ^ a * (n / 2 ^ k * 2 ^ (k - a)) + r := by ring
          conv_lhs => rw [h1']
          rw [Nat.mul_add_div (by positivity)]
        have heven : 2 ^ (k - a) % 2 = 0 := by
          have h3 : 1 ≤ k - a := by omega
          have h4 : 2 ^ (k - a) = 2 * 2 ^ (k - a - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel h3]
          rw [h4]; omega
        have hmul_even : (n / 2 ^ k * 2 ^ (k - a)) % 2 = 0 := by
          rw [Nat.mul_mod, heven]; simp
        rw [h2, Nat.add_mod, hmul_even] at hn0
        simpa using hn0
      have hr_q_lt : r / 2 ^ a < 2 ^ (k - a) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact hr_lt
      have heven_pow : 2 ^ (k - a) % 2 = 0 := by
        have h3 : 1 ≤ k - a := by omega
        have h4 : 2 ^ (k - a) = 2 * 2 ^ (k - a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h3]
        rw [h4]; omega
      have hq_succ_le : r / 2 ^ a + 1 < 2 ^ (k - a) := by omega
      have hdecomp : r = 2 ^ a * (r / 2 ^ a) + r % 2 ^ a := (Nat.div_add_mod r (2 ^ a)).symm
      have hrmod : r % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
      calc 2 ^ a + r = 2 ^ a + (2 ^ a * (r / 2 ^ a) + r % 2 ^ a) := by rw [← hdecomp]
        _ = 2 ^ a * (r / 2 ^ a + 1) + r % 2 ^ a := by ring
        _ < 2 ^ a * (r / 2 ^ a + 1) + 2 ^ a := by omega
        _ = 2 ^ a * (r / 2 ^ a + 2) := by ring
        _ ≤ 2 ^ a * 2 ^ (k - a) := Nat.mul_le_mul_left _ hq_succ_le
        _ = 2 ^ k := by rw [hpow]
    have hdiv : (2 ^ a + n) / 2 ^ k = n / 2 ^ k := by
      have h1 : 2 ^ a + n = 2 ^ k * (n / 2 ^ k) + (2 ^ a + n % 2 ^ k) := by
        have := Nat.div_add_mod n (2 ^ k); omega
      rw [h1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, add_zero]
    rw [hdiv]

lemma finsetToBitmask_testBit_nat {m : ℕ} (S : Finset (Fin m)) (k : ℕ) :
    (finsetToBitmask S).testBit k = decide (∃ j ∈ S, j.1 = k) := by
  unfold finsetToBitmask
  induction S using Finset.induction_on generalizing k with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : (∑ j ∈ s, 2 ^ j.1).testBit a.1 = false := by
      rw [ih a.1]; simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro j hj heq
      exact ha (Fin.ext heq ▸ hj)
    rw [testBit_two_pow_add_of_false hfa k, ih k]
    by_cases hka : k = a.1
    · subst hka; simp
    · simp only [hka, decide_false, Bool.false_or]
      congr 1; apply propext
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, Finset.mem_insert_of_mem hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hka
        · exact ⟨j, hj', rfl⟩

lemma finsetToBitmask_testBit {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    (finsetToBitmask S).testBit i.1 = decide (i ∈ S) := by
  rw [finsetToBitmask_testBit_nat]
  congr 1; apply propext
  constructor
  · rintro ⟨j, hj, heq⟩; exact Fin.ext heq ▸ hj
  · intro hi; exact ⟨i, hi, rfl⟩

lemma bitmaskToFinset_finsetToBitmask {m : ℕ} (S : Finset (Fin m)) :
    bitmaskToFinset m (finsetToBitmask S) = S := by
  ext i
  simp [bitmaskToFinset, finsetToBitmask_testBit]

lemma finsetToBitmask_lt {m : ℕ} (S : Finset (Fin m)) : finsetToBitmask S < 2 ^ m := by
  unfold finsetToBitmask
  calc ∑ i ∈ S, 2 ^ i.1 ≤ ∑ i : Fin m, 2 ^ i.1 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2 ^ m - 1 := by
        clear S
        induction m with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, Fin.val_castSucc]
          rw [ih]
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
    _ < 2 ^ m := Nat.sub_lt (by positivity) Nat.one_pos

lemma finsetToBitmask_bitmaskToFinset {m mask : ℕ} (hmask : mask < 2 ^ m) :
    finsetToBitmask (bitmaskToFinset m mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [finsetToBitmask_testBit_nat]
  by_cases hkm : k < m
  · simp only [bitmaskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ht : mask.testBit k = true
    · rw [ht]; simp only [decide_eq_true_eq]; exact ⟨⟨k, hkm⟩, ht, rfl⟩
    · have hf : mask.testBit k = false := Bool.eq_false_iff.mpr ht
      rw [hf]; simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro j hj heq; subst heq; rw [hf] at hj; cases hj
  · have hge : m ≤ k := by omega
    have hlt : mask < 2 ^ k := lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by omega) hge)
    rw [Nat.testBit_lt_two_pow hlt]
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro j _ heq; omega

lemma finsetToBitmask_empty (m : ℕ) : finsetToBitmask (∅ : Finset (Fin m)) = 0 := by
  simp [finsetToBitmask]

lemma finsetToBitmask_eq_zero_iff {m : ℕ} (S : Finset (Fin m)) :
    finsetToBitmask S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    have := bitmaskToFinset_finsetToBitmask S
    rw [h] at this
    rw [← this]
    ext i; simp [bitmaskToFinset]
  · rintro rfl; exact finsetToBitmask_empty m

/-- Computable canonical equivalence `{ A : Finset (Fin m) // A.Nonempty } ≃ Fin (2^m - 1)`
via `A ↦ finsetToBitmask A - 1` and `j ↦ bitmaskToFinset m (j + 1)`. -/
def nonemptySubsetsEquivExec (m : ℕ) : { A : Finset (Fin m) // A.Nonempty } ≃ Fin (2 ^ m - 1) where
  toFun p := ⟨finsetToBitmask p.1 - 1, by
    have hlt := finsetToBitmask_lt p.1
    have hne : finsetToBitmask p.1 ≠ 0 := fun h =>
      Finset.nonempty_iff_ne_empty.mp p.2 ((finsetToBitmask_eq_zero_iff p.1).mp h)
    omega⟩
  invFun j := ⟨bitmaskToFinset m (j.1 + 1), by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hlt : j.1 + 1 < 2 ^ m := by
      have := j.2
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have h := finsetToBitmask_bitmaskToFinset hlt
    rw [he, finsetToBitmask_empty] at h
    omega⟩
  left_inv p := by
    apply Subtype.ext
    have hne : finsetToBitmask p.1 ≠ 0 := fun h =>
      Finset.nonempty_iff_ne_empty.mp p.2 ((finsetToBitmask_eq_zero_iff p.1).mp h)
    have hadd : finsetToBitmask p.1 - 1 + 1 = finsetToBitmask p.1 := by omega
    simp only [hadd, bitmaskToFinset_finsetToBitmask]
  right_inv j := by
    apply Fin.ext
    have hlt : j.1 + 1 < 2 ^ m := by
      have := j.2
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    simp only [finsetToBitmask_bitmaskToFinset hlt]
    omega

/-! ## 4. Canonical `ℕ`-Encodings of `FiniteMatroid`, `WiretapDAG`, and Rational Vectors -/

/-- Rank table of a finite matroid `M` on `Fin a` listed in canonical bitmask order `0 .. 2^a - 1`. -/
def matroidRankList {a : ℕ} (M : FiniteMatroid a) : List ℕ :=
  (List.range (2 ^ a)).map (fun mask => M.rank (bitmaskToFinset a mask))

/-- Canonical `ℕ`-encoding of a finite matroid `(a, M)`. -/
def encodeMatroid (p : Σ a : ℕ, FiniteMatroid a) : ℕ :=
  Encodable.encode (p.1, matroidRankList p.2)

/-- Canonical `ℕ`-encoding of a wiretap DAG `G`. -/
def encodeDAG (G : WiretapDAG) : ℕ :=
  Encodable.encode
    (G.numV,
     G.numE,
     G.source.1,
     finsetToBitmask G.sinks,
     (List.finRange G.numE).map (fun e => (G.tail e).1),
     (List.finRange G.numE).map (fun e => (G.head e).1),
     (List.range (2 ^ G.numE)).filter (fun mask => decide (bitmaskToFinset G.numE mask ∈ G.wiretaps)))

/-- Canonical `ℕ`-encoding of a rational set function `v : Finset (Fin m) → ℚ`. -/
def encodeRatVec {m : ℕ} (v : Finset (Fin m) → ℚ) : ℕ :=
  Encodable.encode (m, (List.range (2 ^ m)).map (fun mask => qrepOfRat (v (bitmaskToFinset m mask))))

/-- Decode a list of `QRep` entries (in bitmask order) into `Finset (Fin m) → ℚ`. -/
def decodeRatVec (m : ℕ) (L : List QRep) : Finset (Fin m) → ℚ :=
  fun A => ratOfQRep (L.getD (finsetToBitmask A) (0, 0, 1))

/-! ## 5. `WiretapDAG.Iso` and Capacity Invariance -/

/-- Isomorphism between two wiretap DAGs preserving source, sinks, incidence, and wiretap sets. -/
structure WiretapDAG.Iso (G₁ G₂ : WiretapDAG) where
  vEquiv : Fin G₁.numV ≃ Fin G₂.numV
  eEquiv : Fin G₁.numE ≃ Fin G₂.numE
  map_source : vEquiv G₁.source = G₂.source
  map_sinks : G₁.sinks.map vEquiv.toEmbedding = G₂.sinks
  map_tail : ∀ e : Fin G₁.numE, vEquiv (G₁.tail e) = G₂.tail (eEquiv e)
  map_head : ∀ e : Fin G₁.numE, vEquiv (G₁.head e) = G₂.head (eEquiv e)
  map_wiretaps : G₁.wiretaps.image (fun Z => Z.map eEquiv.toEmbedding) = G₂.wiretaps

namespace WiretapDAG.Iso

variable {G₁ G₂ : WiretapDAG}

/-- Symmetric isomorphism `G₂ ≅ G₁`. -/
def symm (iso : WiretapDAG.Iso G₁ G₂) : WiretapDAG.Iso G₂ G₁ where
  vEquiv := iso.vEquiv.symm
  eEquiv := iso.eEquiv.symm
  map_source := by rw [← iso.map_source, Equiv.symm_apply_apply]
  map_sinks := by
    rw [← iso.map_sinks]
    ext v
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
    · intro hv; exact ⟨iso.vEquiv v, ⟨v, hv, rfl⟩, Equiv.symm_apply_apply _ _⟩
  map_tail e := by
    have h := iso.map_tail (iso.eEquiv.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact (Equiv.symm_apply_eq iso.vEquiv).mpr h.symm
  map_head e := by
    have h := iso.map_head (iso.eEquiv.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact (Equiv.symm_apply_eq iso.vEquiv).mpr h.symm
  map_wiretaps := by
    rw [← iso.map_wiretaps]
    ext Z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      convert hW using 1
      ext e
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩; simpa using he'
      · intro he; exact ⟨iso.eEquiv e, ⟨e, he, rfl⟩, Equiv.symm_apply_apply _ _⟩
    · intro hZ
      refine ⟨Z.map iso.eEquiv.toEmbedding, ⟨Z, hZ, rfl⟩, ?_⟩
      ext e
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩; simpa using he'
      · intro he; exact ⟨iso.eEquiv e, ⟨e, he, rfl⟩, Equiv.symm_apply_apply _ _⟩

lemma isSimple_iff (iso : WiretapDAG.Iso G₁ G₂) : G₁.IsSimple ↔ G₂.IsSimple := by
  constructor
  · intro h₁ e₁ e₂ ht hh
    have ht' : G₁.tail (iso.eEquiv.symm e₁) = G₁.tail (iso.eEquiv.symm e₂) := by
      apply iso.vEquiv.injective
      rw [iso.map_tail, iso.map_tail, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ht]
    have hh' : G₁.head (iso.eEquiv.symm e₁) = G₁.head (iso.eEquiv.symm e₂) := by
      apply iso.vEquiv.injective
      rw [iso.map_head, iso.map_head, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hh]
    exact iso.eEquiv.symm.injective (h₁ _ _ ht' hh')
  · intro h₂ e₁ e₂ ht hh
    have ht' : G₂.tail (iso.eEquiv e₁) = G₂.tail (iso.eEquiv e₂) := by
      rw [← iso.map_tail, ← iso.map_tail, ht]
    have hh' : G₂.head (iso.eEquiv e₁) = G₂.head (iso.eEquiv e₂) := by
      rw [← iso.map_head, ← iso.map_head, hh]
    exact iso.eEquiv.injective (h₂ _ _ ht' hh')

/-- Transport a `WiretapCode G₁ n K` along an isomorphism `iso : WiretapDAG.Iso G₁ G₂`. -/
def transportCode (iso : WiretapDAG.Iso G₁ G₂) {n K : ℕ} (c : WiretapCode G₁ n K) :
    WiretapCode G₂ n K where
  K_pos := c.K_pos
  numRand := c.numRand
  numRand_pos := c.numRand_pos
  randDist := c.randDist
  sourceEnc m r e₂ he₂ :=
    c.sourceEnc m r (iso.eEquiv.symm e₂) (by
      apply iso.vEquiv.injective
      rw [iso.map_tail, Equiv.apply_symm_apply, iso.map_source, he₂])
  relay e₂ he₂ ins :=
    c.relay (iso.eEquiv.symm e₂)
      (fun h => he₂ (by
        have := congrArg iso.vEquiv h
        rw [iso.map_tail, Equiv.apply_symm_apply, iso.map_source] at this
        exact this))
      (fun e₁' he₁' => ins (iso.eEquiv e₁') (by
        rw [← iso.map_head, he₁', iso.map_tail, Equiv.apply_symm_apply]))
  dec t₂ ht₂ ins :=
    c.dec (iso.vEquiv.symm t₂)
      (by
        rw [← iso.map_sinks] at ht₂
        rcases Finset.mem_map.mp ht₂ with ⟨t₁, ht₁, ht₁_eq⟩
        simpa [← ht₁_eq] using ht₁)
      (fun e₁' he₁' => ins (iso.eEquiv e₁') (by
        rw [← iso.map_head, he₁', Equiv.apply_symm_apply]))

lemma transportCode_evalEdge (iso : WiretapDAG.Iso G₁ G₂) {n K : ℕ} (c : WiretapCode G₁ n K)
    (m : Fin K) (r : Fin c.numRand) (e₂ : Fin G₂.numE) :
    (iso.transportCode c).evalEdge m r e₂ = c.evalEdge m r (iso.eEquiv.symm e₂) := by
  -- Induction on G₂.topoOrd (G₂.tail e₂)
  suffices ∀ (k : ℕ) (e₂ : Fin G₂.numE), G₂.topoOrd (G₂.tail e₂) = k →
      (iso.transportCode c).evalEdge m r e₂ = c.evalEdge m r (iso.eEquiv.symm e₂) from
    this (G₂.topoOrd (G₂.tail e₂)) e₂ rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro e₂ hk
    by_cases hs : G₂.tail e₂ = G₂.source
    · have hs₁ : G₁.tail (iso.eEquiv.symm e₂) = G₁.source := by
        apply iso.vEquiv.injective
        rw [iso.map_tail, Equiv.apply_symm_apply, iso.map_source, hs]
      rw [WiretapCode.evalEdge_source (iso.transportCode c) m r e₂ hs,
          WiretapCode.evalEdge_source c m r (iso.eEquiv.symm e₂) hs₁]
      rfl
    · have hs₁ : G₁.tail (iso.eEquiv.symm e₂) ≠ G₁.source := by
        intro h; apply hs
        have := congrArg iso.vEquiv h
        rw [iso.map_tail, Equiv.apply_symm_apply, iso.map_source] at this
        exact this
      rw [WiretapCode.evalEdge_relay (iso.transportCode c) m r e₂ hs,
          WiretapCode.evalEdge_relay c m r (iso.eEquiv.symm e₂) hs₁]
      change c.relay (iso.eEquiv.symm e₂) hs₁
          (fun e₁' _ => (iso.transportCode c).evalEdge m r (iso.eEquiv e₁')) =
        c.relay (iso.eEquiv.symm e₂) hs₁ (fun e₁' _ => c.evalEdge m r e₁')
      congr 1
      funext e₁' he₁'
      have hhead₂ : G₂.head (iso.eEquiv e₁') = G₂.tail e₂ := by
        rw [← iso.map_head, he₁', iso.map_tail, Equiv.apply_symm_apply]
      have hlt : G₂.topoOrd (G₂.tail (iso.eEquiv e₁')) < k := by
        rw [← hk, ← hhead₂]
        exact G₂.acyclic (iso.eEquiv e₁')
      rw [ih _ hlt (iso.eEquiv e₁') rfl, Equiv.symm_apply_apply]

lemma transportCode_sinkErrorProb (iso : WiretapDAG.Iso G₁ G₂) {n K : ℕ} (c : WiretapCode G₁ n K)
    (t₂ : Fin G₂.numV) (ht₂ : t₂ ∈ G₂.sinks) :
    (iso.transportCode c).sinkErrorProb t₂ ht₂ =
      c.sinkErrorProb (iso.vEquiv.symm t₂) (by
        rw [← iso.map_sinks] at ht₂
        rcases Finset.mem_map.mp ht₂ with ⟨t₁, ht₁, ht₁_eq⟩
        simpa [← ht₁_eq] using ht₁) := by
  have ht₁ : iso.vEquiv.symm t₂ ∈ G₁.sinks := by
    rw [← iso.map_sinks] at ht₂
    rcases Finset.mem_map.mp ht₂ with ⟨t₁, ht₁, ht₁_eq⟩
    simpa [← ht₁_eq] using ht₁
  unfold WiretapCode.sinkErrorProb WiretapCode.decodeAt WiretapCode.inputDist
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdec : (iso.transportCode c).dec t₂ ht₂ (fun e' _ => (iso.transportCode c).evalEdge p.1 p.2 e') =
      c.dec (iso.vEquiv.symm t₂) ht₁ (fun e₁' _ => c.evalEdge p.1 p.2 e₁') := by
    change c.dec (iso.vEquiv.symm t₂) ht₁
        (fun e₁' _ => (iso.transportCode c).evalEdge p.1 p.2 (iso.eEquiv e₁')) =
      c.dec (iso.vEquiv.symm t₂) ht₁ (fun e₁' _ => c.evalEdge p.1 p.2 e₁')
    congr 1; funext e₁' _
    exact (iso.transportCode_evalEdge c p.1 p.2 (iso.eEquiv e₁')).trans
      (by rw [Equiv.symm_apply_apply])
  rw [hdec]; rfl

lemma transportCode_wiretapLeakage (iso : WiretapDAG.Iso G₁ G₂) {n K : ℕ} (c : WiretapCode G₁ n K)
    (Z₁ : Finset (Fin G₁.numE)) :
    (iso.transportCode c).wiretapLeakage (Z₁.map iso.eEquiv.toEmbedding) =
      c.wiretapLeakage Z₁ := by
  unfold WiretapCode.wiretapLeakage mutualInfo
  set Z₂ := Z₁.map iso.eEquiv.toEmbedding
  let eSub : { e : Fin G₁.numE // e ∈ Z₁ } ≃ { e : Fin G₂.numE // e ∈ Z₂ } :=
    { toFun := fun x => ⟨iso.eEquiv x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨iso.eEquiv.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hx_eq⟩
        simpa [← hx_eq] using hx⟩
      left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply _ _) }
  let eObs : ({ e : Fin G₁.numE // e ∈ Z₁ } → (Fin n → Bool)) ≃
      ({ e : Fin G₂.numE // e ∈ Z₂ } → (Fin n → Bool)) :=
    Equiv.arrowCongr eSub (Equiv.refl _)
  have hjoint : (iso.transportCode c).tapJointDist Z₂ =
      (c.tapJointDist Z₁).map (Equiv.prodCongr (Equiv.refl (Fin K)) eObs) := by
    apply probDist_ext; intro ⟨m, y⟩
    simp only [WiretapCode.tapJointDist, ProbDist.map, WiretapCode.inputDist]
    -- Show map (f) = (map g).map h
    have hcomp : ∀ p : Fin K × Fin c.numRand,
        (p.1, fun e : { e // e ∈ Z₂ } => (iso.transportCode c).evalEdge p.1 p.2 e.1) =
        Equiv.prodCongr (Equiv.refl (Fin K)) eObs
          (p.1, fun e : { e // e ∈ Z₁ } => c.evalEdge p.1 p.2 e.1) := by
      intro p
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
      congr 1
      funext e
      simp only [eObs, Equiv.arrowCongr_apply, eSub]
      exact iso.transportCode_evalEdge c p.1 p.2 e.1
    trans (∑ p : Fin K × Fin c.numRand,
        if Equiv.prodCongr (Equiv.refl (Fin K)) eObs
          (p.1, fun e : { e // e ∈ Z₁ } => c.evalEdge p.1 p.2 e.1) = (m, y)
        then (letI : Nonempty (Fin K) := ⟨⟨0, c.K_pos⟩⟩; (ProbDist.uniform.prod c.randDist).pmf p)
        else 0)
    · refine Finset.sum_congr rfl fun p _ => ?_
      exact ite_congr (by rw [hcomp p]) (fun _ => rfl) (fun _ => rfl)
    · set hbij := Equiv.prodCongr (Equiv.refl (Fin K)) eObs
      symm
      trans (∑ b : Fin K × ({ e : Fin G₁.numE // e ∈ Z₁ } → (Fin n → Bool)),
          ∑ p : Fin K × Fin c.numRand,
            if hbij b = (m, y) ∧ (p.1, fun e : { e // e ∈ Z₁ } => c.evalEdge p.1 p.2 e.1) = b
            then (letI : Nonempty (Fin K) := ⟨⟨0, c.K_pos⟩⟩; (ProbDist.uniform.prod c.randDist).pmf p)
            else 0)
      · refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : hbij b = (m, y)
        · simp only [hb, true_and, ↓reduceIte]
          exact Finset.sum_congr rfl fun a _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)
        · simp [hb]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (p.1, fun e : { e // e ∈ Z₁ } => c.evalEdge p.1 p.2 e.1)]
        · simp only [and_true]
        · intro b _ hb; rw [if_neg (fun h => hb h.2.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hfst : ((iso.transportCode c).tapJointDist Z₂).fst = (c.tapJointDist Z₁).fst := by
    rw [hjoint]
    apply probDist_ext; intro m
    simp only [ProbDist.fst, ProbDist.map]
    rw [Finset.sum_comm]
    trans (∑ x : Fin K × ({ e : Fin G₁.numE // e ∈ Z₁ } → (Fin n → Bool)),
        if x.1 = m then (c.tapJointDist Z₁).pmf x else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rcases x with ⟨m₀, y₀⟩
      rw [Finset.sum_eq_single (eObs y₀)]
      · simp [Equiv.prodCongr_apply]
      · intro y _ hy
        rw [if_neg]
        intro h
        have h2 := congrArg Prod.snd h
        simp only [Equiv.prodCongr_apply, Prod.map_apply] at h2
        exact hy h2.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'; simp [hm']
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsnd : ((iso.transportCode c).tapJointDist Z₂).snd = (c.tapJointDist Z₁).snd.map eObs := by
    rw [hjoint]
    apply probDist_ext; intro y
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    trans (∑ x : Fin K × ({ e : Fin G₁.numE // e ∈ Z₁ } → (Fin n → Bool)),
        if eObs x.2 = y then (c.tapJointDist Z₁).pmf x else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rcases x with ⟨m₀, y₀⟩
      rw [Finset.sum_eq_single m₀]
      · simp [Equiv.prodCongr_apply]
      · intro m' _ hm'
        rw [if_neg]
        intro h
        have h1 := congrArg Prod.fst h
        simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply] at h1
        exact hm' h1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      by_cases hy : eObs y₁ = y
      · simp [hy]
      · simp [hy]
  rw [hfst, hsnd, shannonEntropy_map_equiv, hjoint, shannonEntropy_map_equiv]

lemma weakSecrecyCap_eq (iso : WiretapDAG.Iso G₁ G₂) :
    weakSecrecyCap G₁ = weakSecrecyCap G₂ := by
  have hiff : ∀ R : ℝ, WeaklyAchievable G₁ R ↔ WeaklyAchievable G₂ R := by
    have hdir : ∀ {A B : WiretapDAG} (i : WiretapDAG.Iso A B) (R : ℝ),
        WeaklyAchievable A R → WeaklyAchievable B R := by
      intro A B i R ⟨hR0, n, hn, c, herr, hleak⟩
      refine ⟨hR0, n, hn, fun j => i.transportCode (c j), ?_, ?_⟩
      · intro t₂ ht₂
        have heq : (fun j => (i.transportCode (c j)).sinkErrorProb t₂ ht₂) =
            (fun j => (c j).sinkErrorProb (i.vEquiv.symm t₂) (by
              rw [← i.map_sinks] at ht₂
              rcases Finset.mem_map.mp ht₂ with ⟨t₁, ht₁, ht₁_eq⟩
              simpa [← ht₁_eq] using ht₁)) :=
          funext fun j => i.transportCode_sinkErrorProb (c j) t₂ ht₂
        rw [heq]
        exact herr _ _
      · intro Z₂ hZ₂
        rw [← i.map_wiretaps] at hZ₂
        rcases Finset.mem_image.mp hZ₂ with ⟨Z₁, hZ₁, rfl⟩
        have heq : (fun j => (i.transportCode (c j)).wiretapLeakage (Z₁.map i.eEquiv.toEmbedding) / (n j : ℝ)) =
            (fun j => (c j).wiretapLeakage Z₁ / (n j : ℝ)) :=
          funext fun j => by rw [i.transportCode_wiretapLeakage (c j) Z₁]
        rw [heq]
        exact hleak Z₁ hZ₁
    intro R
    exact ⟨hdir iso R, hdir iso.symm R⟩
  unfold weakSecrecyCap
  congr 1; ext R; exact hiff R

lemma perfectSecrecyCap_eq (iso : WiretapDAG.Iso G₁ G₂) :
    perfectSecrecyCap G₁ = perfectSecrecyCap G₂ := by
  have hiff : ∀ R : ℝ, PerfectlyAchievable G₁ R ↔ PerfectlyAchievable G₂ R := by
    have hdir : ∀ {A B : WiretapDAG} (i : WiretapDAG.Iso A B) (R : ℝ),
        PerfectlyAchievable A R → PerfectlyAchievable B R := by
      intro A B i R ⟨hR0, n, K, hn, hrate, c, herr, hleak⟩
      refine ⟨hR0, n, K, hn, hrate, fun j => i.transportCode (c j), ?_, ?_⟩
      · intro j t₂ ht₂
        rw [i.transportCode_sinkErrorProb (c j) t₂ ht₂]
        exact herr j _ _
      · intro j Z₂ hZ₂
        rw [← i.map_wiretaps] at hZ₂
        rcases Finset.mem_image.mp hZ₂ with ⟨Z₁, hZ₁, rfl⟩
        rw [i.transportCode_wiretapLeakage (c j) Z₁]
        exact hleak j Z₁ hZ₁
    intro R
    exact ⟨hdir iso R, hdir iso.symm R⟩
  unfold perfectSecrecyCap
  congr 1; ext R; exact hiff R

end WiretapDAG.Iso

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
