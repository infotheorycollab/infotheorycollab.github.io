import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.MarkedGrid

/-! Exact bounded arithmetic for the rational approximation of normalized
logarithms. Only comparisons of natural powers enter the algorithm. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff

noncomputable def ratio (A B C : ℕ) : ℝ :=
  (Real.log A - Real.log B) / (Real.log A - Real.log C)

def testDigit (A B C q t : ℕ) : Bool :=
  decide (A ^ t * B ^ q ≤ A ^ q * C ^ t)

def digit (A B C q : ℕ) :=
  ((List.range q).filter (fun i => testDigit A B C q (i+1))).length

variable {α : Type} [Primcodable α]

theorem prim_pow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem prim_digit {a b c q : α → ℕ} (ha : Primrec a) (hb : Primrec b)
    (hc : Primrec c) (hq : Primrec q) : Primrec fun x => digit (a x) (b x) (c x) (q x) := by
  have ht : Primrec (fun x : α × ℕ => testDigit (a x.1) (b x.1) (c x.1) (q x.1) (x.2+1)) :=
    Primrec.nat_le.decide.comp
      (Primrec.nat_mul.comp (prim_pow.comp (ha.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
        ((prim_pow.comp hb hq).comp Primrec.fst))
      (Primrec.nat_mul.comp ((prim_pow.comp ha hq).comp Primrec.fst)
        (prim_pow.comp (hc.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
  unfold digit
  simp only [← List.filterMap_eq_filter]
  refine Primrec.list_length.comp (Primrec.listFilterMap (Primrec.list_range.comp hq) ?_)
  exact (Primrec.ite (Primrec.eq.comp ht (Primrec.const true))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂

variable {A B C : ℕ}

theorem testDigit_iff (hC : 0 < C) (hB : C ≤ B) (hA : C < A) (q t : ℕ) :
    testDigit A B C q t = true ↔ (t : ℝ) ≤ (q : ℝ) * ratio A B C := by
  have ha : (0 : ℝ) < A := Nat.cast_pos.mpr (hC.trans hA)
  have hb : (0 : ℝ) < B := Nat.cast_pos.mpr (hC.trans_le hB)
  have hc : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hd : 0 < Real.log A - Real.log C :=
    sub_pos.mpr (Real.log_lt_log hc (by exact_mod_cast hA))
  rw [testDigit,decide_eq_true_eq,← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,
    ratio,← mul_div_assoc,le_div_iff₀ hd]
  constructor <;> intro h <;> linarith only [h]


theorem digit_approx (hC : 0 < C) (hB : C ≤ B) (hA : C < A) (hle : B ≤ A) {q : ℕ}
    (hq : 0 < q) : dist ((digit A B C q : ℝ) / q) (ratio A B C) ≤ 1 / (q : ℝ) := by
  have hb : (0 : ℝ) < B := Nat.cast_pos.mpr (hC.trans_le hB)
  have hc : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hd : 0 < Real.log A - Real.log C :=
    sub_pos.mpr (Real.log_lt_log hc (by exact_mod_cast hA))
  have hr : 0 ≤ ratio A B C := div_nonneg
    (sub_nonneg.mpr (Real.log_le_log hb (by exact_mod_cast hle))) hd.le
  have hu : ratio A B C ≤ 1 := (div_le_one hd).mpr
    (sub_le_sub_left (Real.log_le_log hc (by exact_mod_cast hB)) _)
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  let r := (q:ℝ) * ratio A B C
  have hr' : 0 ≤ r := mul_nonneg hq'.le hr
  have hl : ⌊r⌋₊ ≤ q := by
    exact_mod_cast (Nat.floor_le hr').trans (mul_le_of_le_one_right hq'.le hu)
  let L := (List.range q).filter (fun i => testDigit A B C q (i+1))
  have he : L.toFinset = Finset.range ⌊r⌋₊ := by
    ext i
    simp only [List.mem_toFinset,L,List.mem_filter,List.mem_range,Finset.mem_range,
      testDigit_iff hC hB hA]
    change i < q ∧ ((i+1 : ℕ) : ℝ) ≤ r ↔ _
    rw [← Nat.le_floor_iff hr']
    omega
  have hlen : digit A B C q = ⌊r⌋₊ := by
    change L.length = _
    rw [← List.toFinset_card_of_nodup (show L.Nodup from (List.nodup_range).filter _),he,
      Finset.card_range]
  rw [hlen,Real.dist_eq,abs_le]
  have hf := Nat.floor_le hr'
  have hg := Nat.lt_floor_add_one r
  unfold r at hf hg ⊢
  constructor <;> field_simp <;> linarith

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_pow,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_digit,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.testDigit_iff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.digit_approx] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
