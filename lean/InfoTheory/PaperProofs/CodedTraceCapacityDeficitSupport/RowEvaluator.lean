import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.IntegerLog

/-! A histogram row contains one record for each distinct pair of integer
numerators (channel numerator, reference numerator). A record also carries
the multiplicity and the integer upper witnesses for its log and power. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

structure RowTerm where
  c : ℕ
  q : ℕ
  copies : ℕ
  l : ℕ
  r : ℕ
  z : ℕ
  w : ℕ

def RowTerm.mass (x : RowTerm) := x.c * x.copies
def RowTerm.logBound (x : RowTerm) : ℤ := x.z + ((x.r : ℤ) - x.l) * logScale

/-- Integer-only verification of an entire histogram. -/
def rowTests (S u v : ℕ) (xs : List RowTerm) : Bool :=
  xs.all fun x => checkTerm (x.c * S) x.q x.l x.r x.z x.w u v

def rowLogBound (xs : List RowTerm) : ℤ :=
  (xs.map fun x => (x.mass : ℤ) * x.logBound).sum

def rowPowerBound (xs : List RowTerm) : ℕ :=
  (xs.map fun x => x.mass * x.w).sum

noncomputable def rowLogSum (S : ℕ) (xs : List RowTerm) : ℝ :=
  (xs.map fun x => x.mass * log2 (((x.c * S : ℕ) : ℝ) / x.q)).sum

noncomputable def rowMoment (S u v : ℕ) (xs : List RowTerm) : ℝ :=
  (xs.map fun x => (x.mass : ℝ) * (((x.c * S : ℕ) : ℝ) / x.q) ^ ((u:ℝ) / v)).sum

theorem rowTests_sound {S u v : ℕ} {xs : List RowTerm} (h : rowTests S u v xs = true) :
    (logScale:ℝ) * rowLogSum S xs ≤ rowLogBound xs ∧
    (logScale:ℝ) * rowMoment S u v xs ≤ rowPowerBound xs := by
  induction xs with
  | nil => simp [rowLogSum, rowMoment, rowLogBound, rowPowerBound]
  | cons x xs ih =>
    simp only [rowTests, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨l,p⟩ := checkTerm_sound h.1
    obtain ⟨l',p'⟩ := ih h.2
    have hs : (0:ℝ) < logScale := by norm_num [logScale]
    rw [le_div_iff₀ hs] at p
    have h₁ := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg x.mass)
    have h₂ := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg x.mass)
    unfold rowLogSum rowMoment rowLogBound rowPowerBound at *
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Nat.cast_add, Nat.cast_mul, RowTerm.logBound, Int.cast_sub] at *
    constructor
    · linarith only [h₁,l']
    · linarith only [h₂,p']

/-- Sufficient integer inequalities for normalized KL and a Rényi moment.
The KL target is in millionths, and the moment is scaled by 2^48. -/
def rowCertificate (S u v m D cap A : ℕ) (xs : List RowTerm) : Bool :=
  rowTests S u v xs && decide ((xs.map RowTerm.mass).sum = D ∧
    rowLogBound xs * 1000000 ≤ (cap:ℤ) * m * D * logScale ∧ rowPowerBound xs ≤ A)

theorem rowCertificate_sound {S u v m D cap A : ℕ} {xs : List RowTerm}
    (hm : 0 < m) (hD : 0 < D) (h : rowCertificate S u v m D cap A xs = true) :
    (xs.map RowTerm.mass).sum = D ∧
    rowLogSum S xs / D / m ≤ (cap:ℝ) / 1000000 ∧
    rowMoment S u v xs / D ≤ (A:ℝ) / (D * logScale) := by
  simp only [rowCertificate, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨l,p⟩ := rowTests_sound h.1
  obtain ⟨mass,kl,pow⟩ := h.2
  have hs : (0:ℝ) < logScale := by norm_num [logScale]
  have hl : (rowLogBound xs:ℝ) * 1000000 ≤ (cap:ℝ) * m * D * logScale := by exact_mod_cast kl
  have hp : (rowPowerBound xs:ℝ) ≤ A := by exact_mod_cast pow
  refine ⟨mass, ?_, ?_⟩
  · rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    apply le_of_mul_le_mul_right _ hs
    linarith only [l,hl]
  · rw [mul_comm (D:ℝ), ← div_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
    rw [le_div_iff₀ hs, mul_comm]
    exact p.trans hp

theorem rowMoment_pos {S u v : ℕ} {xs : List RowTerm} (h : rowTests S u v xs = true)
    (hD : 0 < (xs.map RowTerm.mass).sum) : 0 < rowMoment S u v xs := by
  induction xs with
  | nil => simp at hD
  | cons x xs ih =>
    simp only [rowTests, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha,hb,_⟩ := of_decide_eq_true h.1
    simp only [List.map_cons, List.sum_cons] at hD
    unfold rowMoment at *
    simp only [List.map_cons, List.sum_cons]
    rcases Nat.eq_zero_or_pos x.mass with hzero|hpos
    · simpa [hzero] using ih h.2 (by simpa [hzero] using hD)
    · exact add_pos_of_pos_of_nonneg (by positivity)
        (List.sum_nonneg (fun t ht => by
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
          positivity))

/-- Translate the row checks into normalized KL and a logarithmic moment bound.
Both logarithms use base 2. -/
theorem certified_row_radii {S u v m D cap A l r z : ℕ} {xs : List RowTerm}
    (hm : 0 < m) (hD : 0 < D) (h : rowCertificate S u v m D cap A xs = true)
    (hA : 0 < A)
    (hlo : D * logScale * 2 ^ r ≤ A * 2 ^ l)
    (hhi : A * 2 ^ l ≤ 2 * (D * logScale * 2 ^ r))
    (hu : (logFloorSum (A * 2 ^ l) (D * logScale * 2 ^ r) + 17) * logScale ≤
      z * logFloorSum 2 1) :
    rowLogSum S xs / D / m ≤ (cap:ℝ) / 1000000 ∧
    log2 (rowMoment S u v xs / D) ≤ ((z:ℝ) + ((r:ℝ)-l)*logScale) / logScale := by
  obtain ⟨hM,hK,hP⟩ := rowCertificate_sound hm hD h
  refine ⟨hK,?_⟩
  have hs : 0 < logScale := by decide
  have hh := log2_upper_sound hA (Nat.mul_pos hD hs) hlo hhi hu
  rw [Nat.cast_mul] at hh
  have hpos := rowMoment_pos (Bool.and_eq_true _ _ |>.mp h).1 (hM.symm ▸ hD)
  refine le_trans ?_ ((le_div_iff₀ (Nat.cast_pos.mpr hs)).mpr ((mul_comm _ _).le.trans hh))
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hP)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

/-- Arimoto exponent in terms of log moment rather than Rényi divergence,
at the simultaneous-erasure ceiling. -/
noncomputable def histogramExponent (S u v m D T : ℕ) (xs : List RowTerm) :=
  ((u:ℝ) * (1 - 1 / 2 ^ T) - v * log2 (rowMoment S u v xs / D) / m) / (u + (v:ℝ))

theorem histogramExponent_lower {S u v m D T : ℕ} {xs : List RowTerm}
    {B : ℝ} (h : log2 (rowMoment S u v xs / D) ≤ B) :
    ((u:ℝ) * (1 - 1 / 2 ^ T) - v * B / m) / (u + (v:ℝ)) ≤
      histogramExponent S u v m D T xs := by
  unfold histogramExponent
  gcongr

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``rowTests_sound, ``rowCertificate_sound, ``certified_row_radii,
      ``histogramExponent_lower] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
