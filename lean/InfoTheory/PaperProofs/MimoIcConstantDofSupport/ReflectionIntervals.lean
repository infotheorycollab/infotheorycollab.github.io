import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReflectionSequence

/-! The lower branch of the breakpoint recurrence, and the reduction of
both orientations of the antenna array to one closed formula. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
variable {K M N i j : ℕ}

/-- For one user per cell this is the B sequence starting at zero. -/
def lowerBreak (K i : ℕ) := (term K i : ℝ)/term K (i+1)

theorem lower_zero (K : ℕ) : lowerBreak K 0 = 0 := by simp [lowerBreak,term]

theorem lower_step (hK : 3 ≤ K) (i : ℕ) :
    lowerBreak K (i+1) = 1/((K:ℝ)-1-lowerBreak K i) := by
  have ha : 0 < (term K (i+1):ℝ) := by exact_mod_cast term_pos hK i
  have hb : 0 < (term K (i+2):ℝ) := by exact_mod_cast term_pos hK (i+1)
  have hh := congrArg (Nat.cast (R:=ℝ)) (term_rec hK i)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one] at hh
  have he : (K:ℝ)-1-lowerBreak K i = (term K (i+2):ℝ)/term K (i+1) := by
    unfold lowerBreak
    field_simp
    linarith
  rw [he,one_div,inv_div]
  rfl

theorem lower_strict (hK : 3 ≤ K) : StrictMono (lowerBreak K) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have ha : 0 < (term K (i+1):ℝ) := by exact_mod_cast term_pos hK i
  have hb : 0 < (term K (i+2):ℝ) := by exact_mod_cast term_pos hK (i+1)
  rw [lowerBreak,lowerBreak,div_lt_div_iff₀ ha hb]
  exact_mod_cast (show term K i*term K (i+2) < term K (i+1)*term K (i+1) by
    rw [determinant hK i]; omega)

theorem interval_ratio (hK : 3 ≤ K) (hN : 0 < N) :
    Interval K M N i ↔ lowerBreak K i < (M:ℝ)/N ∧ (M:ℝ)/N ≤ lowerBreak K (i+1) := by
  have ha : 0 < (term K (i+1):ℝ) := by exact_mod_cast term_pos hK i
  have hb : 0 < (term K (i+2):ℝ) := by exact_mod_cast term_pos hK (i+1)
  have hn : 0 < (N:ℝ) := by positivity
  rw [lowerBreak,lowerBreak,div_lt_div_iff₀ ha hn,div_le_div_iff₀ hn hb]
  rw [mul_comm (M:ℝ),mul_comm (M:ℝ)]
  unfold Interval
  norm_cast

theorem interval_unique (hK : 3 ≤ K) (hN : 0 < N) (hi : Interval K M N i)
    (hj : Interval K M N j) : i = j := by
  obtain ⟨a,b⟩ := (interval_ratio hK hN).mp hi
  obtain ⟨c,d⟩ := (interval_ratio hK hN).mp hj
  have h₁ := (lower_strict hK).lt_iff_lt.mp (a.trans_le d)
  have h₂ := (lower_strict hK).lt_iff_lt.mp (c.trans_le b)
  omega

theorem oriented_value (hK : 3 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (h : Interval K (min M N) (max M N) i) :
    envelopeDoF K M N =
      crossing (min M N) (max M N) (term K (i+1)) (term K (i+2)) (term K i) := by
  rcases le_total M N with hm|hm
  · rw [min_eq_left hm,max_eq_right hm] at h ⊢
    obtain ⟨_,_,ht⟩ := interval_hull hK h
    exact ht.value (by omega) hM hN (term_pos hK i)
  · rw [min_eq_right hm,max_eq_left hm] at h ⊢
    obtain ⟨_,_,ht⟩ := interval_hull hK h
    rw [ht.reciprocal.value (by omega) hM hN (term_pos hK i),crossing,crossing,min_comm]

theorem regime_interval (hK : 3 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hr : (K:ℝ)-1 < (M:ℝ)/N+(N:ℝ)/M) :
    ∃! i, Interval K (min M N) (max M N) i := by
  have hs : (K-1)*M*N < M*M + N*N := by
    have hm : 0 < (M:ℝ) := by positivity
    have hn : 0 < (N:ℝ) := by positivity
    field_simp at hr
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast [Nat.cast_sub (show 1 ≤ K by omega)]
    linarith
  have hh : ∃ i, Interval K (min M N) (max M N) i := by
    rcases le_total M N with hm|hm
    · rw [min_eq_left hm,max_eq_right hm]
      exact interval_exists hK hM hm hs
    · rw [min_eq_right hm,max_eq_left hm]
      exact interval_exists hK hN hm (by linarith)
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,hi,fun j hj => interval_unique hK (by omega) hj hi⟩

open Lean in
run_cmd do
  for decl in #[``lower_zero,``lower_step,``lower_strict,``interval_ratio,``interval_unique,
    ``oriented_value,``regime_interval] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
