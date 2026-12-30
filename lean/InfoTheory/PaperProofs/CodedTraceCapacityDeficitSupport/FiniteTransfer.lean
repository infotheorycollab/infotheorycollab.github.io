import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.LiftReference

/-! Theorem 3(c) from a common multiset reference and one finite
incidence certificate per binary input. No asymptotic numerical estimate
is used in this transfer. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel
noncomputable section

def MatchedInput (m T N D : ℕ) (ref : ReferenceData) (rows : List (List RowTerm)) (x : ℕ) :=
  ∃ (table : ℕ) (ids : List ℕ) (xs : List RowTerm), xs ∈ rows ∧
    checkCounts m x table = true ∧ incidenceTest T N table ref ids xs = true ∧
    (xs.map RowTerm.mass).sum = D

def CertifiedHalf (m T : ℕ) (α C E : ℝ) : Prop :=
  let W := halfChannel m T
  let R := 1 - 1 / (2:ℝ)^T
  traceCapacity (1/2) (by norm_num) (by norm_num) T ≤ W.capacity / m ∧
  W.capacity / m ≤ C ∧
  (∃ Q : ProbDist (Fin T → Trace m), OnFibers bag Q ∧
    (∀ w, AbsCont (dmcRow W w) Q ∧ klDivergence (dmcRow W w) Q / m ≤ C) ∧
    E ≤ (α-1)/α * (R - renyiMaximum W Q α / m)) ∧
  ∀ n : ℕ, m ≤ n → ∀ (M : Type) [Fintype M] [Nonempty M] (e : M ↪ (Fin n → Bool))
    (D : DMC (Fin T → Trace n) M), R ≤ log2 (Fintype.card M) / n →
      1 - decoderError (halfChannel n T) e D ≤ (2:ℝ)^((m:ℝ) - E*n)

variable {m T N S D u v : ℕ} {ref : ReferenceData} {rows : List (List RowTerm)}

theorem finite_row_identity (h : referenceTest m T N S D ref = true) (hS : 0 < S)
    (hD : D = 2^(m*T)) (hm : 0 < m) (hu : 0 < u) (hv : 0 < v)
    (hall : ∀ x < 2^m, MatchedInput m T N D ref rows x) (w : Fin m → Bool) :
    let W := halfChannel m T
    let Q := orderedReference (referenceBag h hS (by rw [hD]; positivity))
    let α := 1 + (u:ℝ) / v
    AbsCont (dmcRow W w) Q ∧ ∃ xs ∈ rows,
      klDivergence (dmcRow W w) Q = rowLogSum S xs / D ∧
      (α-1)/α * (1 - 1/(2:ℝ)^T - renyiRow W Q α w / m) =
        histogramExponent S u v m D T xs := by
  intro W Q α
  obtain ⟨x,hx,hw⟩ := inputBits_cover w
  obtain ⟨table,ids,xs,hxs,hc,hi,hM⟩ := hall x hx
  obtain ⟨hac,hg⟩ := histogram_identity h hS hD hc w hw hi hM
  obtain ⟨hord,hk,hr⟩ := ordered_radii _ w α hac
  refine ⟨hord,xs,hxs,?_,?_⟩
  · rw [hk,row_kl_sum]
    exact hg log2
  · let s := (u:ℝ)/v
    have hs : 0 < s := by unfold s; positivity
    have he : renyiMoment (halfBagChannel m T) (referenceBag h hS (by rw [hD]; positivity)) α w =
        rowMoment S u v xs / D := by
      rw [show α = 1+s by rfl,moment_as_row _ _ _ hac hs]
      exact hg (fun z => z^s)
    rw [hr,renyiRow,he,histogramExponent]
    unfold α
    rw [add_sub_cancel_left]
    field_simp
    ring

/-- Transfer numerical row bounds to exactly the same ordered output PMF
for both radii, then to all block lengths and stochastic decoders. -/
theorem finite_transfer (h : referenceTest m T N S D ref = true) (hS : 0 < S)
    (hD : D = 2^(m*T)) (hm : 0 < m) (hu : 0 < u) (hv : 0 < v)
    (hall : ∀ x < 2^m, MatchedInput m T N D ref rows x)
    {E C : ℝ} (hb : ∀ xs ∈ rows,
      rowLogSum S xs / D / m ≤ C ∧ E ≤ histogramExponent S u v m D T xs) :
    CertifiedHalf m T (1 + (u:ℝ)/v) C E := by
  let W := halfChannel m T
  let Q := orderedReference (referenceBag h hS (by rw [hD]; positivity))
  let α := 1 + (u:ℝ)/v
  let R := 1 - 1/(2:ℝ)^T
  have ha : 1 < α := lt_add_of_pos_right _ (by positivity)
  have hi (w) : AbsCont (dmcRow W w) Q ∧ klDivergence (dmcRow W w) Q / m ≤ C ∧
      E ≤ (α-1)/α * (R - renyiRow W Q α w / m) := by
    obtain ⟨hac,xs,hxs,hk,hr⟩ := finite_row_identity h hS hD hm hu hv hall w
    obtain ⟨hk',hr'⟩ := hb xs hxs
    exact ⟨hac,by rw [hk]; exact hk',hr'.trans_eq hr.symm⟩
  have hp : 0 < (m:ℝ) := by positivity
  have hc := topsoe_bound W Q (fun w => (hi w).1)
    (fun w => (div_le_iff₀ hp).mp (hi w).2.1)
  have he : E ≤ (α-1)/α * (R - renyiMaximum W Q α / m) := by
    obtain ⟨w,_,hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (renyiRow W Q α)
    rw [renyiMaximum,hw]
    exact (hi w).2.2
  have hs (w y) (hwy : 0 < W.trans w y) : 0 < Q.pmf y :=
    (Q.nonneg y).lt_of_ne (fun hq => hwy.ne' ((hi w).1 y hq.symm))
  refine ⟨traceCapacity_le_block _ _ _ _ hm, (div_le_iff₀ hp).mpr hc,
    ⟨Q,liftUniform_fibers _ _ _,fun w => ⟨(hi w).1,(hi w).2.1⟩,he⟩,?_⟩
  intro n hn M _ _ e decoder hR
  refine (trace_arimoto (1/2) (by norm_num) (by norm_num) T hm hn e decoder Q hs ha hR).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)) _)

end
end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``finite_row_identity,``finite_transfer] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
