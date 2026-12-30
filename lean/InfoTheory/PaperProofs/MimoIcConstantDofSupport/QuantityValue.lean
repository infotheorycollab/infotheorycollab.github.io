import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReflectionIntervals

/-! The Liu–Yang quantity formula (arXiv:1309.6727v2, (12)–(13)), specialized
to K cells with one user in each cell. The increasing B sequence starts at
zero. The decreasing A sequence is its reciprocal for positive indices.
In the A branch at the first interval, 1/A₀ is encoded directly as zero. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
variable {K M N i : ℕ}

def upperBreak (K i : ℕ) := 1/lowerBreak K (i+1)

theorem upper_rec (hK : 3 ≤ K) (i : ℕ) :
    upperBreak K i = (K:ℝ)-1-lowerBreak K i := by
  rw [upperBreak,lower_step hK i,one_div,one_div,inv_inv]

theorem upper_first (hK : 3 ≤ K) : upperBreak K 0 = (K:ℝ)-1 := by
  rw [upper_rec hK,lower_zero,sub_zero]

theorem upper_step (hK : 3 ≤ K) (i : ℕ) :
    upperBreak K (i+1) = (K:ℝ)-1-1/upperBreak K i := by
  rw [upper_rec hK (i+1),upperBreak,one_div,one_div,inv_inv]

theorem upper_interval (hK : 3 ≤ K) (hM : 0 < M) (hN : 0 < N) :
    Interval K N M i ↔ upperBreak K i ≤ (M:ℝ)/N ∧
      (M:ℝ)/N * lowerBreak K i < 1 := by
  have ha : 0 < (term K (i+1):ℝ) := by exact_mod_cast term_pos hK i
  have hb : 0 < (term K (i+2):ℝ) := by exact_mod_cast term_pos hK (i+1)
  have hn : 0 < (N:ℝ) := by positivity
  rw [upperBreak,lowerBreak,lowerBreak,one_div,inv_div,div_le_div_iff₀ ha hn,
    div_mul_div_comm,div_lt_iff₀ (mul_pos hn ha),one_mul]
  rw [and_comm,mul_comm (M:ℝ) (term K i:ℝ), mul_comm (N:ℝ) (term K (i+1):ℝ),
    mul_comm (M:ℝ) (term K (i+1):ℝ)]
  unfold Interval
  norm_cast

def quantityAt (K M N i : ℕ) :=
  if M ≤ N then min ((M:ℝ)/(1+lowerBreak K i)) ((N:ℝ)/(1+upperBreak K i))
  else min ((M:ℝ)/(1+upperBreak K i)) ((N:ℝ)/(1+lowerBreak K i))

open scoped Classical
def quantity (K M N : ℕ) : ℝ :=
  if h : ∃ i, Interval K (min M N) (max M N) i then quantityAt K M N h.choose else 0

theorem quantity_at (hK : 3 ≤ K) (hN : 0 < N)
    (hi : Interval K (min M N) (max M N) i) :
    quantity K M N = quantityAt K M N i := by
  have h : ∃ i, Interval K (min M N) (max M N) i := ⟨i,hi⟩
  rw [quantity,dite_eq_left h,interval_unique hK (by omega) h.choose_spec hi]

theorem quantity_crossing (hK : 3 ≤ K) (M N i : ℕ) :
    quantityAt K M N i =
      crossing (min M N) (max M N) (term K (i+1)) (term K (i+2)) (term K i) := by
  have ha : 0 < (term K (i+1):ℝ) := by exact_mod_cast term_pos hK i
  have he (x y : ℕ) :
      (x:ℝ)/(1+(y:ℝ)/term K (i+1)) =
        (term K (i+1):ℝ)*x/((term K (i+1):ℝ)+y) := by
    rw [← div_self ha.ne', ← add_div, div_div_eq_mul_div]
    ring
  unfold quantityAt crossing upperBreak lowerBreak
  rw [one_div,inv_div]
  by_cases h : M ≤ N
  · rw [ite_eq_left h,min_eq_left h,max_eq_right h,he,he,min_comm]
  · rw [ite_eq_right h,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),he,he]

theorem regime_one_value (hK : 3 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hr : (K:ℝ)-1 < (M:ℝ)/N+(N:ℝ)/M) :
    envelopeDoF K M N = quantity K M N := by
  obtain ⟨i,hi,_⟩ := regime_interval hK hM hN hr
  rw [quantity_at hK hN hi,quantity_crossing hK,oriented_value hK hM hN hi]

open Lean in
run_cmd do
  for decl in #[``upper_rec,``upper_first,``upper_step,``upper_interval,``quantity_at,
    ``quantity_crossing,``regime_one_value] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
