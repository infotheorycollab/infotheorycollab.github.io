import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectRates

/-! Simultaneous component codes with one common description of the previous noise block. -/
open InfoTheory.Bridge Finset Filter
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {I X Z Y U : Type} [Fintype I] [Fintype Z] [Fintype U]
  {Xp Yp Zp : I → Type} [∀ i, Fintype (Zp i)] (μ : ProbDist (Bundle Z Zp))

lemma slack {r : ℝ} {R C : I → ℝ} (hr : 0 < r)
    (h : ∀ i, R i = 0 ∨ R i < C i) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ∀ i, R i = 0 ∨ R i + ε < C i := by
  let d : Option I → ℝ := fun o => Option.elim o r fun i =>
    if R i = 0 then r else C i - R i
  obtain ⟨a,_,ha⟩ := exists_min_image univ d univ_nonempty
  have hp : 0 < d a := by
    cases a with
    | none => exact hr
    | some i =>
      by_cases hi : R i = 0
      · simpa [d, hi] using hr
      · simpa [d, hi] using sub_pos.mpr ((h i).resolve_left hi)
  refine ⟨d a / 2, half_pos hp, (half_lt_self hp).trans_le (ha none (mem_univ _)), fun i => ?_⟩
  by_cases hi : R i = 0
  · exact Or.inl hi
  have ht : d a ≤ C i - R i := by simpa [d, hi] using ha (some i) (mem_univ _)
  exact Or.inr (by linarith)

variable [∀ i, Nonempty (Zp i)] (K : Z → Msg Zp → U → ℝ) (hK : Valid K)

lemma description_exists {Rd ε δ : ℝ} {fb : Bool} (he : 0 < ε) (hd : 0 < δ)
    (hc : (fb = true ∧ (gains μ proj K).1 + ε < Rd) ∨ Subsingleton U) :
    ∀ᶠ n : ℕ in atTop, ∃ (J : (Fin n → Bundle Z Zp) → Fin (count n Rd))
      (d : (Fin n → Z) → Fin (count n Rd) → Fin n → U),
      (fb = false → ∀ x y, J x = J y) ∧
      avg (iidDist μ n) (fun x => flag (¬typical (pair μ (kernel K hK)) (loss μ K hK proj) ε
        (fun t => (x t,d (fun j => (x j).1) (J x) t)))) ≤ δ := by
  obtain ⟨a⟩ := inhabited_of_law μ
  haveI := inhabited_of_law (kernel K hK a)
  rcases hc with ⟨rfl,hr⟩|hs
  · obtain ⟨r,h₁,h₂⟩ := exists_between hr
    filter_upwards [describe μ (kernel K hK) Prod.fst (proposal μ K hK)
      (proposal_pos μ K hK) (loss μ K hK proj) (gains_nonneg μ proj K hK)
      (rate_identity μ K hK proj).le he h₁ hd, count_gap h₂] with n hn hg
    obtain ⟨J,d,h⟩ := hn _ hg
    exact ⟨J,d,by simp,h⟩
  · let F := loss μ K hK proj
    let Q := pair μ (kernel K hK)
    filter_upwards [simultaneous Q F he hd] with n hn
    let u : Fin n → U := fun _ => Classical.arbitrary _
    refine ⟨fun _ => ⟨0,count_one n Rd⟩,fun _ _ => u,fun _ _ _ => rfl,?_⟩
    rw [← avg_pair_iid μ (kernel K hK) (fun x => flag (¬typical Q F ε x))] at hn
    have hh (x : Fin n → Bundle Z Zp) (b : Fin n → U) :
        flag (¬typical Q F ε (fun i => (x i,b i))) =
        flag (¬typical Q F ε (fun i => (x i,u i))) := by rw [Subsingleton.elim b u]
    simp_rw [hh, avg_const] at hn
    exact hn

end
end InfoTheory.PaperProofs.Dmbc.Direct
