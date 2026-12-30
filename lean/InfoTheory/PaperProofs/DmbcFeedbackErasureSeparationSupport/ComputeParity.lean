import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardParityBridge

/-! The three-user parity witness, with deterministic common noise. -/
namespace InfoTheory.PaperProofs.Dmbc.Parity
open Finset Bridge Known.Operational Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
noncomputable section

def silent : ProbDist (ZMod 2) where
  pmf a := if a = 0 then 1 else 0
  nonneg a := by split <;> norm_num
  sum_one := by simp

def threeLaw := law 2 silent

def threeCommon := log2 (Fintype.card (ZMod 2)) - shannonEntropy threeLaw.fst

theorem threeCommon_one : threeCommon = 1 := by
  have he : shannonEntropy silent = 0 := by
    unfold shannonEntropy
    apply sum_eq_zero
    intro x _
    by_cases h : x = 0 <;> simp [silent,h,negPLogP,log2]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [threeCommon,threeLaw,law,prod_fst',he]
  simp [log2,ZMod.card,h2]

def threeCuts : Set (Fin 3 → ℝ) :=
  {R | (∀ i, 0 ≤ R i) ∧ (∀ i j, i ≠ j → R i + R j ≤ 1) ∧ ∑ i, R i ≤ 3/2}

theorem threeCuts_eq : cuts 2 1 = threeCuts := by
  ext R
  have ht : (1:ℝ) + min (1 / (↑(2:ℕ):ℝ)) 1 = 3/2 := by norm_num
  unfold cuts threeCuts
  simp only [Set.mem_setOf_eq,ht]
  constructor
  · rintro ⟨hr,hs,he⟩
    refine ⟨hr,fun i j hij => ?_,he⟩
    have hne : ({i,j} : Finset (Fin 3)) ≠ univ := by
      intro heq
      have hc := congrArg Finset.card heq
      simp [hij] at hc
    simpa [hij] using hs {i,j} (insert_nonempty _ _) hne
  rintro ⟨hr,hp,he⟩
  refine ⟨hr,fun S _ hn => ?_,he⟩
  obtain ⟨k,hk⟩ : ∃ k, k ∉ S := by
    by_contra! h
    exact hn (eq_univ_of_forall h)
  have sub : S ⊆ univ.erase k := fun x hx =>
    mem_erase.mpr ⟨fun e => hk (e ▸ hx),mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hr i)).trans ?_
  obtain ⟨i,j,hij,heq⟩ := card_eq_two.mp
    (show (univ.erase k).card = 2 by simp)
  rw [heq]
  simpa [hij] using hp i j hij

private theorem pair_bijective (i j : Fin 3) (h : i ≠ j) :
    Function.Bijective (fun x : Even 2 => (x.val i,x.val j)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y e
    have hi : x.val i = y.val i := congrArg Prod.fst e
    have hj : x.val j = y.val j := congrArg Prod.snd e
    apply Subtype.ext
    funext k
    by_cases hki : k = i
    · exact hki.symm ▸ hi
    by_cases hkj : k = j
    · exact hkj.symm ▸ hj
    have hset : ({k,i,j} : Finset (Fin 3)) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [hki,hkj,h]
    have hs := x.property.trans y.property.symm
    have hex (v : Bits 3) : ∑ l, v l = v k + (v i + v j) := by
      rw [← hset]
      simp [hki,hkj,h]
    rw [hex,hex,hi,hj] at hs
    exact add_right_cancel hs
  rw [Fintype.card_congr (omitEquiv (0 : Fin 3))]
  simp [Bits,ZMod.card,pow_two]

theorem three_pair_uniform (i j : Fin 3) (h : i ≠ j) :
    threeLaw.map (fun z => (z.2 i,z.2 j)) =
      (ProbDist.uniform : ProbDist (ZMod 2)).prod ProbDist.uniform := by
  let e : Even 2 ≃ ZMod 2 × ZMod 2 := Equiv.ofBijective _ (pair_bijective i j h)
  have he : (ProbDist.uniform : ProbDist (ZMod 2 × ZMod 2)) =
      (ProbDist.uniform : ProbDist (ZMod 2)).prod ProbDist.uniform := by
    apply probDist_eq_of_pmf
    intro t
    simp [ProbDist.prod,ProbDist.uniform,Fintype.card_prod,ZMod.card]
    norm_num
  rw [← he,← map_uniform_equiv e]
  let f : Bits 3 → ZMod 2 × ZMod 2 := fun z => (z i,z j)
  change threeLaw.map (f ∘ Prod.snd) = _
  rw [← map_comp_eq,map_snd_eq_snd,threeLaw,law,prod_snd',map_comp_eq]
  rfl

/-- Proposition 2(4) in the single-letter region: all pair projections are
uniform products, yet the feedback sum lies strictly between the two benchmarks. -/
theorem three_witness :
    bitBaseline threeLaw = 0 ∧ threeCommon = 1 ∧
    (∀ i j : Fin 3, i ≠ j → threeLaw.map (fun z => (z.2 i,z.2 j)) =
      (ProbDist.uniform : ProbDist (ZMod 2)).prod ProbDist.uniform) ∧
    region (bitBaseline threeLaw) threeCommon (A silent 2) = threeCuts ∧
    sumCap (poly (bitBaseline threeLaw) threeCommon) = 1 ∧
    sumCap (region (bitBaseline threeLaw) threeCommon (A silent 2)) = 3/2 ∧
    (∑ i, bitBaseline threeLaw i) + threeCommon + T (base threeLaw (coords 3)) = 2 ∧
    (1:ℝ) < 3/2 ∧ (3:ℝ)/2 < 2 := by
  have hb : bitBaseline threeLaw = 0 := baseline_zero silent (n := 2) (by decide)
  have ht : T (base threeLaw (coords 3)) = 1 := total_one silent (n := 2) (by decide)
  rw [hb,threeCommon_one,ht]
  refine ⟨rfl,rfl,three_pair_uniform,?_,?_,?_,?_,by norm_num,by norm_num⟩
  · rw [region_eq silent (by decide) zero_le_one,threeCuts_eq]
  · have hp := poly_peak (B := (0 : Fin 3 → ℝ)) (fun i => le_rfl) (c := 1) zero_le_one
    simpa [sumCap] using hp.csSup_eq
  · rw [Parity.sum_eq silent (by decide) zero_le_one]; norm_num
  simp; norm_num

end

run_cmd do
  for result in #[``three_witness, ``threeCuts_eq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc.Parity

