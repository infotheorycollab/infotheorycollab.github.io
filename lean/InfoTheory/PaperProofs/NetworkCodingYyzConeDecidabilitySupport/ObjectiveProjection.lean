import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EffectiveElimination
import Lean.Util.CollectAxioms

/-! Exact objective projection. The private elimination lemmas are adapted
from StrictLinearIipUndecidabilitySupport.Elimination to keep column zero
fixed throughout elimination, strengthening mere feasibility. -/

namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.LP
open StrictLinearIipUndecidability StrictLinearIipUndecidability.FM

private theorem eval_update (k : ℕ) (x : ℕ → ℝ) (t : ℝ) (r : Row) :
    eval (k+1) (Function.update x k t) r = eval k x r + slope k r * t := by
  rw [eval_succ, Function.update_self]
  congr 1
  unfold eval
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]

private theorem eval_combine (k : ℕ) (x : ℕ → ℝ) (r s : Row)
    (hr : 0 < slope k r) (hs : slope k s < 0) :
    eval k x (combine k r s) =
      -slope k s * eval k x r + slope k r * eval k x s := by
  simp only [slope, SignedCode.value, Int.cast_sub, Int.cast_natCast] at *
  rw [combine, eval_mix]
  have ha : (coeff k r.2).2 ≤ (coeff k r.2).1 := by exact_mod_cast (sub_pos.mp hr).le
  have hb : (coeff k s.2).1 ≤ (coeff k s.2).2 := by exact_mod_cast (sub_neg.mp hs).le
  rw [Nat.cast_sub ha, Nat.cast_sub hb, neg_sub]

private theorem projected (k : ℕ) (rs : List Row) (x : ℕ → ℝ) :
    (∀ r ∈ project k rs, 0 ≤ eval k x r) ↔
    (∀ r ∈ rs, slope k r = 0 → 0 ≤ eval k x r) ∧
    (∀ r ∈ rs, ∀ s ∈ rs, 0 < slope k r → slope k s < 0 →
      0 ≤ -slope k s * eval k x r + slope k r * eval k x s) := by
  have hz (r : Row) : (coeff k r.2).1 = (coeff k r.2).2 ↔ slope k r = 0 := by
    simp [slope, SignedCode.value, sub_eq_zero]
  have hp (r : Row) : (coeff k r.2).2 < (coeff k r.2).1 ↔ 0 < slope k r := by
    simp [slope, SignedCode.value, sub_pos]
  have hn (s : Row) : (coeff k s.2).1 < (coeff k s.2).2 ↔ slope k s < 0 := by
    simp [slope, SignedCode.value, sub_neg]
  constructor
  · intro h
    constructor
    · intro r hr he
      exact h r (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨r, hr, by
        simp [pairs, hz, he]⟩⟩)
    · intro r hr s hs hpr hns
      rw [← eval_combine k x r s hpr hns]
      exact h _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨s, hs, by
        simp [pairs, hz, hp, hn, hpr.ne', hpr, hns]⟩⟩)
  · rintro ⟨hzero, hpair⟩ u hu
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hu
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    simp only [pairs, hz, hp, hn] at h
    split_ifs at h with he hpn
    · exact (List.mem_singleton.mp h).symm ▸ hzero r hr he
    · rw [List.mem_singleton.mp h, eval_combine k x r s hpn.1 hpn.2]
      exact hpair r hr s hs hpn.1 hpn.2
    · simp at h

private theorem separate (rs : List Row) (f g : Row → ℝ)
    (hp : ∀ r ∈ rs, ∀ s ∈ rs, 0 < f r → f s < 0 → 0 ≤ -f s * g r + f r * g s) :
    ∃ t : ℝ, (∀ r ∈ rs, 0 < f r → -g r / f r ≤ t) ∧
      (∀ s ∈ rs, f s < 0 → t ≤ -g s / f s) := by
  classical
  let L := rs.toFinset.filter fun r => 0 < f r
  let U := rs.toFinset.filter fun s => f s < 0
  let bound (r : Row) := -g r / f r
  by_cases hL : L.Nonempty
  · obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image L bound hL
    obtain ⟨hr, hfr⟩ := Finset.mem_filter.mp hr
    refine ⟨bound r, fun u hu fu => hmax u (by simp [L, hu, fu]), ?_⟩
    intro s hs hfs
    unfold bound
    rw [le_div_iff_of_neg hfs, div_mul_eq_mul_div, le_div_iff₀ hfr]
    linarith only [hp r (List.mem_toFinset.mp hr) s hs hfr hfs]
  have hnone (t : ℝ) : ∀ r ∈ rs, 0 < f r → -g r / f r ≤ t :=
    fun r hr hfr => (hL ⟨r, by simp [L, hr, hfr]⟩).elim
  by_cases hU : U.Nonempty
  · obtain ⟨s, _, hmin⟩ := Finset.exists_min_image U bound hU
    exact ⟨bound s, hnone _, fun u hu fu => hmin u (by simp [U, hu, fu])⟩
  exact ⟨0, hnone _, fun s hs hfs => (hU ⟨s, by simp [U, hs, hfs]⟩).elim⟩


def Attains (k : ℕ) (rs : List Row) (t : ℝ) : Prop :=
  ∃ x : ℕ → ℝ, x 0 = t ∧ ∀ r ∈ rs, 0 ≤ eval (k+1) x r

theorem step (m : ℕ) (rs : List Row) (v : ℝ) :
    Attains m (project (m+1) rs) v ↔ Attains (m+1) rs v := by
  let k := m+1
  change (∃ x : ℕ → ℝ, x 0 = v ∧ ∀ r ∈ project k rs, 0 ≤ eval k x r) ↔
    ∃ x : ℕ → ℝ, x 0 = v ∧ ∀ r ∈ rs, 0 ≤ eval (k+1) x r
  constructor
  · rintro ⟨x, he, hx⟩
    obtain ⟨hz, hp⟩ := (projected k rs x).mp hx
    obtain ⟨t, hl, hu⟩ := separate rs (slope k) (eval k x) hp
    refine ⟨Function.update x k t, by simpa [k] using he, fun r hr => ?_⟩
    rw [eval_update]
    rcases lt_trichotomy 0 (slope k r) with h|h|h
    · linarith only [(div_le_iff₀ h).mp (hl r hr h)]
    · simpa [← h] using hz r hr h.symm
    · linarith only [(le_div_iff_of_neg h).mp (hu r hr h)]
  · rintro ⟨x, he, hx⟩
    refine ⟨x, he, (projected k rs x).mpr ⟨?_, ?_⟩⟩
    · intro r hr hz
      simpa [eval_succ, hz] using hx r hr
    · intro r hr s hs hp hn
      have a := mul_nonneg (neg_nonneg.mpr hn.le) (hx r hr)
      have b := mul_nonneg hp.le (hx s hs)
      rw [eval_succ] at a b
      linarith only [a, b]


def toLine (k : ℕ) (rs : List Row) : List Row :=
  (List.range k).foldr (fun i => project (i+1)) rs

theorem line_iff (k : ℕ) (rs : List Row) (v : ℝ) :
    Attains 0 (toLine k rs) v ↔ Attains k rs v := by
  induction k generalizing rs with
  | zero => rfl
  | succ k ih =>
    rw [← step,← ih]
    simp [toLine,List.range_succ]

theorem prim_toLine : Primrec₂ toLine := by
  change Primrec (fun x : ℕ × List Row => toLine x.1 x.2)
  exact Primrec.list_foldr (Primrec.list_range.comp Primrec.fst) Primrec.snd
    (prim_project.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

open Lean in
run_cmd do
  for n in #[``step, ``line_iff, ``prim_toLine] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.LP
