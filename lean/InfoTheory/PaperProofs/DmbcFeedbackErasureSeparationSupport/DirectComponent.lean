import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectPacking
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectStatement

/-! Component channels with decoder side information obtained by conditional description. -/
open InfoTheory.Bridge Finset Filter
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {I X Z Y U : Type} [Fintype I] [Fintype Z] [Fintype U]
  {Xp Yp Zp : I → Type} [∀ i, Fintype (Zp i)] (μ : ProbDist (Bundle Z Zp))

theorem common_pipe [Fintype X] [Fintype Y] (φ : X → Z ≃ Y)
    (hu : uniformizes φ μ.fst) {R δ : ℝ} (hR : R = 0 ∨ R < common μ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Pipe μ φ Prod.fst (fun _ : Fin n → Bundle Z Zp => ()) R δ := by
  obtain ⟨π,hπ⟩ := hu
  haveI := inhabited_of_law μ.fst
  haveI := inhabited_of_law π
  rcases hR with rfl|hr
  · exact Eventually.of_forall fun n => zero_pipe μ φ Prod.fst (fun _ : Fin n → Bundle Z Zp => ()) hd.le
  let F (_ : Unit) (x : Bundle Z Zp) := -log2 (μ.fst.pmf x.1)
  have hm : avg μ (F ()) = shannonEntropy μ.fst := by
    rw [← expected_selfInfo, avg, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro z _
    simp only [F, ← sum_mul, selfInfo]
    change μ.fst.pmf z * _ = _
    split
    next h => rw [le_antisymm h (μ.fst.nonneg z)]; simp
    next => rfl
  let ε := (common μ - R)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hr)
  have hr' : R < log2 (Fintype.card Z) - (shannonEntropy μ.fst + ε) := by
    unfold ε
    unfold common at *
    linarith
  have hp (x : Bundle Z Zp) (hx : 0 < μ.pmf x) : 0 < μ.fst.pmf x.1 :=
    hx.trans_le (single_le_sum (f := fun y => μ.pmf (x.1,y)) (fun y _ => μ.nonneg _) (mem_univ x.2))
  filter_upwards [simultaneous μ F he (half_pos hd),
    pipe_of_likelihood μ φ Prod.fst π (fun a ha => hπ _ (hp a ha)) hr' hd] with n hn h
  apply h _ (fun _ _ => μ.fst) _ hn
  intro x hx
  exact ⟨fun t => hp _ (hx.1 t), by rw [← hm]; exact hx.2 ()⟩

variable [∀ i, Fintype (Xp i)] [∀ i, Fintype (Yp i)]
  (ψ : ∀ i, Xp i → Zp i ≃ Yp i)

lemma private_support (i : I) (a : Bundle Z Zp) (ha : 0 < μ.pmf a) :
    0 < (μ.map (fun z => z.2 i)).pmf (a.2 i) := by
  let w (x : Bundle Z Zp) := if x.2 i = a.2 i then μ.pmf x else 0
  have hh : 0 < w a := by simpa [w] using ha
  exact hh.trans_le (single_le_sum (f := w)
    (fun x _ => by unfold w; split; apply μ.nonneg; exact le_rfl) (mem_univ a))

variable [∀ i, Nonempty (Zp i)] (K : Z → Msg Zp → U → ℝ) (hK : Valid K)

theorem private_pipe (i : I)
    (hu : uniformizes (ψ i) (μ.map (fun z => z.2 i))) {R δ ε : ℝ}
    (hR : R = 0 ∨ R + ε < baseline μ i + (gains μ proj K).2 i) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : Type} (J : (Fin n → Bundle Z Zp) → D)
      (d : (Fin n → Z) → D → Fin n → U),
      avg (iidDist μ n) (fun x => flag (¬typical (pair μ (kernel K hK)) (loss μ K hK proj) ε
        (fun t => (x t,d (fun j => (x j).1) (J x) t)))) ≤ δ / 2 →
      Pipe μ (ψ i) (fun x => x.2 i) (fun x => (fun t => (x t).1, J x)) R δ := by
  obtain ⟨π,hπ⟩ := hu
  haveI := inhabited_of_law π
  rcases hR with rfl|hr
  · exact Eventually.of_forall fun n _ J _ _ => zero_pipe μ (ψ i) (fun x => x.2 i) (fun x : Fin n → Bundle Z Zp => (fun t => (x t).1, J x)) hd.le
  have hr' : R < log2 (Fintype.card (Zp i)) - ((residual μ proj K).2 i + ε) := by
    rw [baseline_eq] at hr
    simp only [gains,Prod.snd_sub,Pi.sub_apply] at hr
    linarith
  filter_upwards [pipe_of_likelihood μ (ψ i) (fun x => x.2 i) π
    (fun a ha => hπ _ (private_support μ i a ha)) hr' hd] with n h D J d ht
  apply h _ (fun u t => posterior μ K hK proj i (u.1 t) (d u.1 u.2 t)) _ ht
  intro x hx
  refine ⟨fun t => posterior_pos μ K hK proj i _ _ (hx.1 t), ?_⟩
  rw [← loss_identity μ K hK proj i]
  exact hx.2 i

end
end InfoTheory.PaperProofs.Dmbc.Direct
