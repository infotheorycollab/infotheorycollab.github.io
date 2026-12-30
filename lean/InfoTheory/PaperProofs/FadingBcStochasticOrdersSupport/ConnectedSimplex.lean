import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ConnectedSimplexWeights

/-! Connected Carathéodory in a nonzero affine hyperplane.
The last dimension records total probability. -/

open Set Module

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem connected_simplex_reduction {S : Set E} (hs : IsPreconnected S)
    (ℓ : E →ₗ[ℝ] ℝ) (hl : ∀ x ∈ S, ℓ x = 1) (hd : 1 < finrank ℝ E)
    {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ (ι : Type u) (_ : Fintype ι), Fintype.card ι < finrank ℝ E ∧
      ∃ (z : ι → E) (w : ι → ℝ), (∀ i, z i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • z i = x := by
  classical
  obtain ⟨ι,hι,z,w,hz,ha,hw,hsum,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hz' (i) := hz (mem_range_self i)
  have hi : LinearIndependent ℝ z := by
    rw [linearIndependent_iff']
    intro s v hv
    have hm := congrArg ℓ hv
    simp only [map_sum,map_smul,map_zero,smul_eq_mul,fun i => hl (z i) (hz' i),mul_one] at hm
    exact (affineIndependent_iff.mp ha) s v hm hv
  rcases hi.fintype_card_le_finrank.lt_or_eq with hc | hc
  · exact ⟨ι,hι,hc,z,w,hz',fun i => (hw i).le,hsum,hx'⟩
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (hc.symm ▸ hd)
  let b := basisOfLinearIndependentOfCardEqFinrank hi hc
  have he : ⇑b = z := coe_basisOfLinearIndependentOfCardEqFinrank hi hc
  obtain ⟨z',v,hz'',hv,⟨j,hj⟩,hvx⟩ :=
    connected_simplex_weights hs ℓ hl b (by rw [he];exact hz') w hw
  rw [he,hx'] at hvx
  have hsum' := congrArg ℓ hvx
  have hxx := congrArg ℓ hx'
  simp only [map_sum,map_smul,smul_eq_mul,fun i => hl (z i) (hz' i),mul_one,hsum] at hxx
  simp only [map_sum,map_smul,smul_eq_mul,fun i => hl (z' i) (hz'' i),mul_one,← hxx] at hsum'
  refine ⟨{i // i ≠ j},inferInstance,(Fintype.card_subtype_lt (p := fun i => i ≠ j) (x := j) (not_not.mpr rfl)).trans_eq hc,
    fun i => z' i, fun i => v i,fun i => hz'' i,fun i => hv i,?_,?_⟩
  · have h₀ : ∑ i : {i // ¬i ≠ j}, v i = 0 := Finset.sum_eq_zero fun i _ => by
      rw [not_not.mp i.2,hj]
    simpa only [h₀,add_zero] using (Fintype.sum_subtype_add_sum_subtype (· ≠ j) v).trans hsum'
  · have h₀ : ∑ i : {i // ¬i ≠ j}, v i • z' i = 0 := Finset.sum_eq_zero fun i _ => by
      rw [not_not.mp i.2,hj,zero_smul]
    simpa only [h₀,add_zero] using
      (Fintype.sum_subtype_add_sum_subtype (· ≠ j) (fun i => v i • z' i)).trans hvx

open Lean in
run_cmd do
  let decl := ``connected_simplex_reduction
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
