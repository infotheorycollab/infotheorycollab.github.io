import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardPair

/-! A shared conditional deterministic part and the Gács–Körner regime. -/
namespace InfoTheory.PaperProofs.Dmbc.Pair
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {Z X U : Type} [Fintype Z] [Fintype X] [Fintype U]
  {Y : Bool → Type} [∀ i, Fintype (Y i)] (μ : ProbDist (Z × X))
  (f : ∀ i, X → Y i) (B : Bool → ℝ) (c : ℝ) (K : Z × X → U)

def CommonPart : Prop := ∀ i, ∃ g : Y i → Z → U,
  ∀ w, μ.pmf w ≠ 0 → K w = g (f i w.2) w.1

def κ := Hc μ K Prod.fst

theorem common_mem (hK : CommonPart μ f K) :
    (κ μ K,fun _ => κ μ K) ∈ tuples μ f := by
  have h := hc_mem_tuples μ Prod.fst Prod.snd μ (map_identity _) K f
  convert h using 1
  refine Prod.ext ?_ (funext fun i => ?_)
  · obtain ⟨g,hg⟩ := hK false
    exact (hc_function μ Prod.snd Prod.fst K (fun x => g (f false x)) hg).symm
  · obtain ⟨g,hg⟩ := hK i
    exact (hc_function μ (fun w => f i w.2) Prod.fst K g hg).symm

theorem common_le (hf : Recover f) (hK : CommonPart μ f K) : κ μ K ≤ J μ f := by
  simpa [T,two_mul] using (pair_bounds μ f hf (common_mem μ f K hK)).2

theorem thin_common (hK : CommonPart μ f K) (hc : 0 ≤ c) (hle : c ≤ κ μ K) :
    (c,fun _ => c) ∈ tuples μ f := by
  rcases hc.eq_or_lt with e|e
  · rw [← e]
    exact tuples_zero μ f
  · have hp := e.trans_le hle
    have h := scale_tuple _ _ (common_mem μ f K hK) (div_nonneg hc hp.le)
      ((div_le_one hp).mpr hle)
    have he : (c / κ μ K) • (κ μ K,fun _ : Bool => κ μ K) = (c,fun _ => c) :=
      Prod.ext (div_mul_cancel₀ _ hp.ne') (funext fun _ => div_mul_cancel₀ _ hp.ne')
    rw [he] at h
    exact h

theorem rectangle (hf : Recover f) (hK : CommonPart μ f K) (hc : 0 ≤ c) (hle : c ≤ κ μ K) :
    region B c (tuples μ f) = rect B c := by
  apply Set.Subset.antisymm
  · intro R hR
    have h := outer μ f B c hf hR
    exact ⟨h.1,h.2.1⟩
  · rintro R ⟨hr,hi⟩
    refine ⟨_,thin_common μ f c K hK hc hle,le_rfl,
      poly_pair (sub_nonneg.mpr le_rfl) hr ?_ ?_⟩
    · intro i
      simpa using hi i
    · simp only [Pi.add_apply]
      linarith [hi false,hi true]

theorem rect_sum (hf : Recover f) (hK : CommonPart μ f K) (hB : ∀ i, 0 ≤ B i)
    (hc : 0 ≤ c) (hle : c ≤ κ μ K) :
    sumCap (region B c (tuples μ f)) = B false + B true + 2*c := by
  have hu := (gain_upper μ f B c hf hB hc).trans (min_le_left _ _)
  have hl : c ≤ gain μ f B c := (gain_opt μ f B c hf hB hc).2
    ⟨_,⟨thin_common μ f c K hK hc hle,le_rfl⟩,by simp [T,two_mul]⟩
  unfold gain at *
  linarith

theorem rect_strict (hf : Recover f) (hK : CommonPart μ f K) (hB : ∀ i, 0 ≤ B i)
    (hc : 0 ≤ c) (hle : c ≤ κ μ K) (hlt : c < J μ f) :
    sumCap (region B c (tuples μ f)) < B false + B true + c + J μ f := by
  rw [rect_sum μ f B c K hf hK hB hc hle]
  linarith

def conditionalLaw :=
  μ.map (fun w => (f false w.2, f true w.2, K w, w.1))

theorem common_eq (hf : Recover f) (hK : CommonPart μ f K)
    (hi : condMutualInfo (conditionalLaw μ f K) = 0) : J μ f = κ μ K := by
  let z (w : Z × X) := (K w,w.1)
  have e : Hc μ Prod.snd z = Hc μ (fun w => f false w.2) z + Hc μ (fun w => f true w.2) z := by
    rw [pair_hc f hf μ Prod.snd z true,Hc_chain]
    have h : Hc μ (fun w => f false w.2) z -
        Hc μ (fun w => f false w.2) (fun w => (f true w.2,z w)) = 0 := by
      simp only [Hc_eq,H,z]
      unfold conditionalLaw condMutualInfo at hi
      simp only [map_comp_eq] at hi
      linarith! only [hi]
    exact congrArg (fun r => r + Hc μ (fun w => f true w.2) z) (sub_eq_zero.mp h).symm
  have he (i : Bool) : Hc μ (fun w => f i w.2) Prod.fst -
      Hc μ (fun w => f i w.2) z = κ μ K := by
    obtain ⟨g,hg⟩ := hK i
    exact hc_function μ _ _ _ g hg
  obtain ⟨g,hg⟩ := hK false
  have hw : Hc μ Prod.snd Prod.fst - Hc μ Prod.snd z = κ μ K :=
    hc_function μ Prod.snd Prod.fst K (fun x => g (f false x)) hg
  rw [J_eq]
  unfold entropy
  linarith [he false,he true]

theorem common_cuts (hf : Recover f) (hK : CommonPart μ f K) (hB : ∀ i, 0 ≤ B i)
    (hc : 0 ≤ c) (hi : condMutualInfo (conditionalLaw μ f K) = 0) :
    region B c (tuples μ f) = cuts B c (J μ f) ∧ gain μ f B c = min c (κ μ K) := by
  have he := common_eq μ f K hf hK hi
  rcases le_total c (κ μ K) with hl|hl
  · refine ⟨Set.Subset.antisymm (outer μ f B c hf) ?_,?_⟩
    · rw [rectangle μ f B c K hf hK hc hl]
      exact fun _ h => ⟨h.1,h.2.1⟩
    · rw [gain,rect_sum μ f B c K hf hK hB hc hl,min_eq_left hl]
      ring
  · refine ⟨Set.Subset.antisymm (outer μ f B c hf) ?_,?_⟩
    · rintro R ⟨hr,hR,hs⟩
      refine ⟨_,common_mem μ f K hK,hl,poly_pair (sub_nonneg.mpr hl) hr ?_ ?_⟩
      · intro i
        simp only [Pi.add_apply]
        linarith [hR i]
      · simp only [Pi.add_apply]
        linarith
    · rw [min_eq_right hl]
      exact le_antisymm ((gain_upper μ f B c hf hB hc).trans
        ((min_le_right _ _).trans_eq he)) ((gain_opt μ f B c hf hB hc).2
          ⟨_,⟨common_mem μ f K hK,hl⟩,by simp [T,two_mul]⟩)

open Lean in
run_cmd do
  for decl in [``common_mem, ``common_le, ``rectangle, ``rect_sum, ``rect_strict, ``common_cuts] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Pair
