import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.GridColumn

/-! Sparse certificates for the capacity comparison at deletion probability
k/10. Membership and mass are checked before using the exact row logarithms. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Classical

variable {m T N S D k : ℕ} {ref : ReferenceData}

private theorem grid_support_of_sum {Y : Type} [Fintype Y] (P : ProbDist Y)
    (s : Finset Y) (h : ∑ y ∈ s, P.pmf y = 1) (y : Y) (hy : y ∉ s) : P.pmf y = 0 := by
  have hz : ∑ z ∈ Finset.univ \ s, P.pmf z = 0 := by
    have hu := Finset.sum_sdiff (s₁ := s) (s₂ := Finset.univ)
      (f := P.pmf) (Finset.subset_univ s)
    rw [h,P.sum_one] at hu
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => P.nonneg z)).mp hz y
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hy⟩)

theorem grid_histogram (hk : k ≤ 10) (h : referenceTest m T N S D ref = true) (hS : 0 < S)
    (hD : D = 10^(m*T)) {x table : ℕ} (hc : checkCounts m x table = true)
    (w : Fin m → Bool) (hw : inputBits m x = List.ofFn w)
    {xs : List RowTerm} {ids : List ℕ} (hi : incidenceTest T N table (scaledData m T k ref) ids xs = true)
    (hm : (xs.map RowTerm.mass).sum = D) :
    let P := dmcRow (compress (gridChannel m T hk) bag) w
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
  have hp (i) (hi' : i ∈ ids) : P.pmf (f i) = ((scaledData m T k ref i).mass table T : ℝ) / D := by
    obtain ⟨hᵢ,hμ,_⟩ := hcell i (hr i hi')
    have ht := grid_column hk hc hᵢ w hw
    rw [hD,Nat.cast_pow,Nat.cast_ofNat,ReferenceCell.mass,scaledData,hμ]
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
      show ((scaledData m T k ref i).mass table T:ℝ) / D / (((ref i).numerator:ℝ) / ((S:ℝ)*D)) =
        ((scaledData m T k ref i).mass table T:ℝ) * S / (ref i).numerator by field_simp]
    simp only [scaledData]
    ring
  have hmass : ∑ y ∈ s, P.pmf y = 1 := by
    have he := hid (fun _ => 1)
    simp only [mul_one] at he
    rw [he,show (xs.map fun r => (r.mass:ℝ)).sum = ((xs.map RowTerm.mass).sum:ℝ) by
      simp [List.map_map,Function.comp_def],hm,div_self (by positivity)]
  have hout := grid_support_of_sum P s hmass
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

def GridInput (m T k N D : ℕ) (ref : ReferenceData) (rows : List (List RowTerm)) (x : ℕ) :=
  MatchedInput m T N D (scaledData m T k ref) rows x

def GridBound (m T : ℕ) (hk : k ≤ 10) (C : ℝ) :=
  traceCapacity ((k:ℝ)/10) (by positivity) (digit_le_one hk) T ≤
    (gridChannel m T hk).capacity / m ∧
  (gridChannel m T hk).capacity / m ≤ C

theorem grid_transfer (hk : k ≤ 10) (h : referenceTest m T N S D ref = true) (hS : 0 < S)
    (hD : D = 10^(m*T)) (hm : 0 < m) {rows : List (List RowTerm)}
    (hall : ∀ x < 2^m, GridInput m T k N D ref rows x)
    {C : ℝ} (hb : ∀ xs ∈ rows, rowLogSum S xs / D / m ≤ C) :
    GridBound m T hk C := by
  have hd : 0 < D := by rw [hD]; positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let W := gridChannel m T hk
  let V := compress W bag
  let Q := referenceBag h hS hd
  have hi (w) : AbsCont (dmcRow V w) Q ∧ klDivergence (dmcRow V w) Q ≤ C*m := by
    obtain ⟨x,hx,hw⟩ := inputBits_cover w
    obtain ⟨table,ids,xs,hxs,hc,ht,hM⟩ := hall x hx
    obtain ⟨hac,hg⟩ := grid_histogram hk h hS hD hc w hw ht hM
    refine ⟨hac,?_⟩
    rw [row_kl_sum]
    exact (hg log2).trans_le ((div_le_iff₀ hm').mp (hb xs hxs))
  have hv := topsoe_bound V Q (fun w => (hi w).1) (fun w => (hi w).2)
  refine ⟨traceCapacity_le_block _ _ _ _ hm,(div_le_iff₀ hm').mpr ?_⟩
  apply csSup_le (Known.capacity_set_nonempty W)
  rintro _ ⟨P,rfl⟩
  have : Nonempty (Trace m) := ⟨⟨0, Fin.elim0⟩⟩
  rw [← information_compressed W bag (trace_fibers _ _ _ _ _) P]
  exact (Known.mutualInfo_le_capacity V P).trans hv

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``grid_histogram,``grid_transfer] do
    let axs ← collectAxioms result
    let extra := axs.filter fun ax => !#[``propext,``Classical.choice,``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
