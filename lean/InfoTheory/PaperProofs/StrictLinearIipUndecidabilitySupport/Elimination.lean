import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.IntegerCompiler

/-! Exact Fourier–Motzkin projection for sparse integer systems.
Only the first k columns are active. Each projection removes the last active column. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace FM

abbrev Row := SignedCode × List IntegerTerm

def coeff (k : ℕ) (ts : List IntegerTerm) : SignedCode :=
  ts.foldr (fun t a => if t.1 = k then t.2.add a else a) (0, 0)

noncomputable def slope (k : ℕ) (r : Row) : ℝ := (coeff k r.2).value

noncomputable def eval (k : ℕ) (x : ℕ → ℝ) (r : Row) : ℝ :=
  r.1.value + ∑ i ∈ Finset.range k, slope i r * x i

def Feasible (k : ℕ) (rs : List Row) : Prop := ∃ x, ∀ r ∈ rs, 0 ≤ eval k x r

def scaleTerms (a : ℕ) (ts : List IntegerTerm) : List IntegerTerm :=
  ts.map fun t => (t.1, SignedCode.scale a t.2)

def mix (a b : ℕ) (r s : Row) : Row :=
  ((SignedCode.scale a r.1).add (SignedCode.scale b s.1), scaleTerms a r.2 ++ scaleTerms b s.2)

private theorem coeff_append (k : ℕ) (u v : List IntegerTerm) :
    (coeff k (u ++ v)).value = (coeff k u).value + (coeff k v).value := by
  induction u with
  | nil => simp [coeff, SignedCode.value]
  | cons t u ih =>
    simp only [List.cons_append, coeff, List.foldr_cons] at *
    split_ifs <;> simp only [SignedCode.value_add, ih, add_assoc]

private theorem coeff_scale (k a : ℕ) (u : List IntegerTerm) :
    (coeff k (scaleTerms a u)).value = (a : ℤ) * (coeff k u).value := by
  induction u with
  | nil => simp [coeff, scaleTerms, SignedCode.value]
  | cons t u ih =>
    simp only [scaleTerms, List.map_cons, coeff, List.foldr_cons] at *
    split_ifs <;> simp [ih, mul_add]

theorem eval_mix (k a b : ℕ) (x : ℕ → ℝ) (r s : Row) :
    eval k x (mix a b r s) = a * eval k x r + b * eval k x s := by
  simp only [eval, slope, mix, coeff_append, coeff_scale, SignedCode.value_add,
    SignedCode.value_scale, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_add,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem eval_succ (k : ℕ) (x : ℕ → ℝ) (r : Row) :
    eval (k+1) x r = eval k x r + slope k r * x k := by
  simp [eval, Finset.sum_range_succ, add_assoc]

private theorem eval_update (k : ℕ) (x : ℕ → ℝ) (t : ℝ) (r : Row) :
    eval (k+1) (Function.update x k t) r = eval k x r + slope k r * t := by
  rw [eval_succ, Function.update_self]
  congr 1
  unfold eval
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]

def combine (k : ℕ) (r s : Row) : Row :=
  let a := coeff k r.2
  let b := coeff k s.2
  mix (b.2 - b.1) (a.1 - a.2) r s

def pairs (k : ℕ) (r s : Row) : List Row :=
  let a := coeff k r.2
  let b := coeff k s.2
  if a.1 = a.2 then [r] else
  if a.2 < a.1 ∧ b.1 < b.2 then [combine k r s] else []

def project (k : ℕ) (rs : List Row) : List Row :=
  rs.flatMap fun r => rs.flatMap fun s => pairs k r s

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

/-- Projection is exact even if the system is unbounded or has no rows. -/
theorem feasible_project (k : ℕ) (rs : List Row) :
    Feasible k (project k rs) ↔ Feasible (k+1) rs := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hz, hp⟩ := (projected k rs x).mp hx
    obtain ⟨t, hl, hu⟩ := separate rs (slope k) (eval k x) hp
    refine ⟨Function.update x k t, fun r hr => ?_⟩
    rw [eval_update]
    rcases lt_trichotomy 0 (slope k r) with h|h|h
    · linarith only [(div_le_iff₀ h).mp (hl r hr h)]
    · simpa [← h] using hz r hr h.symm
    · linarith only [(le_div_iff_of_neg h).mp (hu r hr h)]
  · rintro ⟨x, hx⟩
    refine ⟨x, (projected k rs x).mpr ⟨?_, ?_⟩⟩
    · intro r hr hz
      simpa [eval_succ, hz] using hx r hr
    · intro r hr s hs hp hn
      have a := mul_nonneg (neg_nonneg.mpr hn.le) (hx r hr)
      have b := mul_nonneg hp.le (hx s hs)
      rw [eval_succ] at a b
      linarith only [a, b]

end FM
end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.feasible_project,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.eval_mix,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.eval_succ] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
