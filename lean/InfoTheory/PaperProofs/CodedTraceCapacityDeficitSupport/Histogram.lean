import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Incidence

/-! One common reference distribution works for all input rows. An input
certificate need only list columns carrying its unit mass. The exact
normalization proves that no positive-probability column was skipped. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Classical
noncomputable section

variable {m T N S D : ℕ} {ref : ReferenceData}

def referenceMass (h : referenceTest m T N S D ref = true) (hS : 0 < S) (hD : 0 < D) :
    ProbDist (Fin N) where
  pmf i := ((ref i).numerator : ℝ) / ((S:ℝ)*D)
  nonneg _ := by positivity
  sum_one := by
    rw [← Finset.sum_div, ← Nat.cast_sum, (reference_sound h).2.2, Nat.cast_mul,
      div_self (by positivity)]

def cellBag (m T : ℕ) (ref : ReferenceData) (i : ℕ) := bag (colTuple m T (ref i).code)

def referenceBag (h : referenceTest m T N S D ref = true) (hS : 0 < S) (hD : 0 < D) :
    ProbDist (TraceBags m T) :=
  (referenceMass h hS hD).map (fun i => cellBag m T ref i.val)

theorem referenceBag_pmf (h : referenceTest m T N S D ref = true)
    (hS : 0 < S) (hD : 0 < D) {i : ℕ} (hi : i < N) :
    (referenceBag h hS hD).pmf (cellBag m T ref i) =
      ((ref i).numerator : ℝ) / ((S:ℝ)*D) := by
  unfold referenceBag
  let j : Fin N := ⟨i,hi⟩
  let f : Fin N → TraceBags m T := fun k => cellBag m T ref k.val
  have hf : Function.Injective f := (reference_sound h).1
  change ((referenceMass h hS hD).map f).pmf (f j) = _
  simp only [ProbDist.map, hf.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem full_support_of_sum {Y : Type} [Fintype Y] (P : ProbDist Y)
    (s : Finset Y) (h : ∑ y ∈ s, P.pmf y = 1) (y : Y) (hy : y ∉ s) : P.pmf y = 0 := by
  have hz : ∑ z ∈ Finset.univ \ s, P.pmf z = 0 := by
    have hu := Finset.sum_sdiff (s₁ := s) (s₂ := Finset.univ)
      (f := P.pmf) (Finset.subset_univ s)
    rw [h,P.sum_one] at hu
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => P.nonneg z)).mp hz y
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hy⟩)

abbrev halfChannel (m T : ℕ) := traceDMC (1/2) (by norm_num) (by norm_num) T m
abbrev halfBagChannel (m T : ℕ) := compress (halfChannel m T) bag

/-- Every grouped term counts exactly the ordered tuples in the indicated
multiset, with the common likelihood ratio used by the numerical tests. -/
theorem histogram_identity (h : referenceTest m T N S D ref = true) (hS : 0 < S)
    (hD : D = 2^(m*T)) {x table : ℕ} (hc : checkCounts m x table = true)
    (w : Fin m → Bool) (hw : inputBits m x = List.ofFn w)
    {xs : List RowTerm} {ids : List ℕ} (hi : incidenceTest T N table ref ids xs = true)
    (hm : (xs.map RowTerm.mass).sum = D) :
    let P := dmcRow (halfBagChannel m T) w
    let Q := referenceBag h hS (by rw [hD]; positivity)
    AbsCont P Q ∧ ∀ g : ℝ → ℝ,
    (∑ y, P.pmf y * g (P.pmf y / Q.pmf y)) =
      (xs.map fun r => (r.mass:ℝ) * g (((r.c * S:ℕ):ℝ) / r.q)).sum / D := by
  intro P Q
  have hd : 0 < D := by rw [hD]; positivity
  obtain ⟨hn,hr,hs⟩ := incidence_sound hi
  obtain ⟨hinj,hcell,_⟩ := reference_sound h
  let f := cellBag m T ref
  let s := ids.toFinset.image f
  have hf : Set.InjOn f ↑ids.toFinset := by
    intro a ha b hb hab
    exact congrArg Fin.val (hinj (a₁ := ⟨a,hr a (List.mem_toFinset.mp ha)⟩)
      (a₂ := ⟨b,hr b (List.mem_toFinset.mp hb)⟩) hab)
  have hp (i) (hi' : i ∈ ids) : P.pmf (f i) = ((ref i).mass table T : ℝ) / D := by
    obtain ⟨hᵢ,hμ,_⟩ := hcell i (hr i hi')
    have ht := column_numerator hc hᵢ w hw
    rw [hD,Nat.cast_pow,Nat.cast_ofNat,ReferenceCell.mass,hμ]
    exact ht
  have hq (i) (hi' : i ∈ ids) : Q.pmf (f i) = ((ref i).numerator : ℝ) / ((S:ℝ)*D) :=
    referenceBag_pmf h hS hd (hr i hi')
  have hid (g : ℝ → ℝ) :
      (∑ y ∈ s, P.pmf y * g (P.pmf y / Q.pmf y)) =
      (xs.map fun r => (r.mass:ℝ) * g (((r.c * S:ℕ):ℝ) / r.q)).sum / D := by
    have he := hs (fun c q => g (((c*S:ℕ):ℝ) / q))
    rw [← he, ← List.sum_toFinset _ hn,Finset.sum_div, Finset.sum_image hf]
    apply Finset.sum_congr rfl
    intro i hi'
    have hi₀ := List.mem_toFinset.mp hi'
    have hpos := (hcell i (hr i hi₀)).2.2
    rw [hp i hi₀,hq i hi₀,Nat.cast_mul,
      show ((ref i).mass table T:ℝ) / D / (((ref i).numerator:ℝ) / ((S:ℝ)*D)) =
        ((ref i).mass table T:ℝ) * S / (ref i).numerator by field_simp]
    ring
  have hmass : ∑ y ∈ s, P.pmf y = 1 := by
    have he := hid (fun _ => 1)
    simp only [mul_one] at he
    rw [he,show (xs.map fun r => (r.mass:ℝ)).sum = ((xs.map RowTerm.mass).sum:ℝ) by
      simp [List.map_map,Function.comp_def],hm,div_self (by positivity)]
  have hout := full_support_of_sum P s hmass
  constructor
  · intro y hy
    by_cases hm' : y ∈ s
    · obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hm'
      have hmem := List.mem_toFinset.mp hi'
      rw [hq i hmem] at hy
      have hpos := (hcell i (hr i hmem)).2.2
      exact False.elim ((by positivity : 0 < ((ref i).numerator:ℝ) / ((S:ℝ)*D)).ne' hy)
    · exact hout y hm'
  · intro g
    rw [← hid g]
    exact (Finset.sum_subset (Finset.subset_univ s)
      (fun y _ hy => by rw [hout y hy,zero_mul])).symm

end
end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``referenceBag_pmf,``histogram_identity] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
