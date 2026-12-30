import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeLog
import Mathlib.Computability.Primrec.Basic

/-! Primitive-recursive implementation of the bounded rational log comparison. -/

open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.Dmbc (logIndex approxTerm approxTerm_error)

/-- Search for the greatest `k` with `2^k b^n ≤ a^n`, where the log argument is `a/b`. -/
def codedLogIndex (a b n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => 2 ^ k * b ^ n ≤ a ^ n) (2 * a * n)

theorem codedLogIndex_primrec :
    Primrec (fun x : ℕ × ℕ × ℕ => codedLogIndex x.1 x.2.1 x.2.2) := by
  let D := ℕ × ℕ × ℕ
  have ha : Primrec (fun x : D => x.1) := Primrec.fst
  have hb : Primrec (fun x : D => x.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun x : D => x.2.2) := Primrec.snd.comp Primrec.snd
  have hcap : Primrec (fun x : D => 2 * x.1 * x.2.2) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) ha) hn
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hstep : Primrec₂ (fun (x : D) (s : ℕ × ℕ) =>
      if 2 ^ (s.1 + 1) * x.2.1 ^ x.2.2 ≤ x.1 ^ x.2.2 then s.1 + 1 else s.2) := by
    have hk : Primrec (fun x : D × (ℕ × ℕ) => x.2.1 + 1) :=
      Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
    have hn' := hn.comp (Primrec.fst : Primrec (Prod.fst : D × (ℕ × ℕ) → D))
    have hleft := Primrec.nat_mul.comp (hpow.comp (Primrec.const 2) hk)
      (hpow.comp (hb.comp Primrec.fst) hn')
    have hright := hpow.comp (ha.comp Primrec.fst) hn'
    exact (Primrec.ite (Primrec.nat_le.comp hleft hright) hk
      (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.nat_rec' hcap (Primrec.const 0) hstep).of_eq
  intro x
  unfold codedLogIndex
  generalize 2 * x.1 * x.2.2 = m
  induction m with
  | zero => rfl
  | succ m ih => simp [Nat.findGreatest_succ, ih]

theorem codedLogIndex_eq {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) (n : ℕ) :
    codedLogIndex a b n = logIndex n ((a : ℚ) / b) := by
  let x : ℚ := (a : ℚ) / b
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have hx : 1 ≤ x := (one_le_div₀ hbQ).2 (by exact_mod_cast hab)
  have hP (k : ℕ) : (2 : ℚ) ^ k ≤ x ^ n ↔ 2 ^ k * b ^ n ≤ a ^ n := by
    dsimp [x]
    rw [div_pow, le_div_iff₀ (pow_pos hbQ n)]
    exact_mod_cast (Iff.rfl : 2 ^ k * b ^ n ≤ a ^ n ↔ 2 ^ k * b ^ n ≤ a ^ n)
  have hsmall : ⌈2 * x * n⌉₊ ≤ 2 * a * n := by
    apply Nat.ceil_le.mpr
    push_cast
    have hxle : x ≤ a := (div_le_iff₀ hbQ).2 <| by
      simpa using mul_le_mul_of_nonneg_left (show (1 : ℚ) ≤ b by exact_mod_cast hb)
        (show (0 : ℚ) ≤ a by positivity)
    gcongr
  have hlarge (k : ℕ) (hk : (2 : ℚ) ^ k ≤ x ^ n) : k ≤ ⌈2 * x * n⌉₊ := by
    have hreal : (2 : ℝ) ^ k ≤ (x : ℝ) ^ n := by exact_mod_cast hk
    have hxR : (0 : ℝ) < x := by exact_mod_cast (zero_lt_one.trans_le hx)
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hklog : (k : ℝ) ≤ log2 x * n := by
      have h := (Real.log_le_log_iff (by positivity) (pow_pos hxR n)).2 hreal
      rw [Real.log_pow, Real.log_pow] at h
      rw [log2, div_mul_eq_mul_div, le_div_iff₀ hlog2]
      nlinarith only [h]
    have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlog : log2 x ≤ 2 * (x : ℝ) := by
      rw [log2, div_le_iff₀ hlog2]
      nlinarith [Real.log_le_sub_one_of_pos hxR, mul_le_mul_of_nonneg_right hhalf hxR.le]
    have hceil : (2 : ℚ) * x * n ≤ (⌈2 * x * n⌉₊ : ℕ) := Nat.le_ceil _
    have hceilR : (2 : ℝ) * (x : ℝ) * (n : ℝ) ≤ (⌈2 * x * n⌉₊ : ℕ) := by exact_mod_cast hceil
    exact_mod_cast hklog.trans ((mul_le_mul_of_nonneg_right hlog (by positivity)).trans hceilR)
  change Nat.findGreatest (fun k => 2 ^ k * b ^ n ≤ a ^ n) (2 * a * n) =
    Nat.findGreatest (fun k => (2 : ℚ) ^ k ≤ x ^ n) ⌈2 * x * n⌉₊
  refine le_antisymm ?_ (Nat.findGreatest_mono (fun k => (hP k).1) hsmall)
  have hzero : 2 ^ (0 : ℕ) * b ^ n ≤ a ^ n := by
    simpa using Nat.pow_le_pow_left hab n
  have hmax := (hP _).2 (Nat.findGreatest_spec
    (P := fun k : ℕ => 2 ^ k * b ^ n ≤ a ^ n) (Nat.zero_le (2 * a * n)) hzero)
  exact Nat.le_findGreatest (hlarge _ hmax) hmax

/-- An unnormalized numerator and positive denominator for the entropy term of `a/b`. -/
def codedEntropyTerm (a b n : ℕ) : ℕ × ℕ :=
  if a = 0 then (0, 1) else (a * codedLogIndex b a n, b * n)

theorem codedEntropyTerm_primrec :
    Primrec (fun x : ℕ × ℕ × ℕ => codedEntropyTerm x.1 x.2.1 x.2.2) := by
  let D := ℕ × ℕ × ℕ
  have ha : Primrec (fun x : D => x.1) := Primrec.fst
  have hb : Primrec (fun x : D => x.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun x : D => x.2.2) := Primrec.snd.comp Primrec.snd
  have hindex := codedLogIndex_primrec.comp (hb.pair (ha.pair hn))
  exact Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (Primrec.const (0, 1))
    ((Primrec.nat_mul.comp ha hindex).pair (Primrec.nat_mul.comp hb hn))

theorem codedEntropyTerm_eq {a b n : ℕ} (hb : 0 < b) (hab : a ≤ b) :
    ((codedEntropyTerm a b n).1 : ℚ) / (codedEntropyTerm a b n).2 =
      approxTerm n ((a : ℚ) / b) := by
  by_cases ha : a = 0
  · simp [ha, codedEntropyTerm, approxTerm]
  · simp only [codedEntropyTerm, ha, ite_false, codedLogIndex_eq (Nat.pos_of_ne_zero ha) hab]
    have hinv : ((a : ℚ) / b)⁻¹ = (b : ℚ) / a := inv_div _ _
    simp only [approxTerm, InfoTheory.PaperProofs.Dmbc.approxLog, hinv, Nat.cast_mul]
    by_cases hn : n = 0
    · simp [hn]
    · field_simp [show (b : ℚ) ≠ 0 by exact_mod_cast hb.ne',
        show (n : ℚ) ≠ 0 by exact_mod_cast hn]

run_cmd do
  for decl in #[``codedLogIndex_primrec, ``codedLogIndex_eq, ``codedEntropyTerm_primrec,
      ``codedEntropyTerm_eq] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
