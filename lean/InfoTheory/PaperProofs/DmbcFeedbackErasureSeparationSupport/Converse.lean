import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Rate

namespace InfoTheory.PaperProofs.Dmbc
open Solutions.WiretapWithFeedbackCapacitySupport Finset Bridge
open scoped Classical
noncomputable section

variable {I X Y Z : Type} {Xp Yp Zp M : I → Type} {n : ℕ}
  (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
  {e : Enc M (Bundle Z Zp) (Bundle X Xp) n}

lemma stateInput (he : Causal true e) (t : Fin n) (v w : Sample M Z Zp n)
    (h : state (publicWord φ ψ e) t v = state (publicWord φ ψ e) t w) :
    e v.1 v.2 t = e w.1 w.2 t := by
  have hp := (Prod.mk.inj h).1
  have hm := (Prod.mk.inj (Prod.mk.inj h).2).1
  rw [hm]
  apply he
  exact fun j _ hj ↦ congrFun hp ⟨j.val,hj⟩

lemma stateNoise (he : Causal true e) (t : Fin n) (v w : Sample M Z Zp n)
    (h : state (publicWord φ ψ e) t v = state (publicWord φ ψ e) t w) :
    (v.2 t).1 = (w.2 t).1 := by
  have hw := congrFun (Prod.mk.inj (Prod.mk.inj h).2).2 t
  change φ (e v.1 v.2 t).1 (v.2 t).1 = φ (e w.1 w.2 t).1 (w.2 t).1 at hw
  rw [stateInput φ ψ he t v w h] at hw
  exact (φ _).injective hw

lemma pastPrivate (he : Causal true e) (i : I) (t : Fin n) (v w : Sample M Z Zp n)
    (h : state (publicWord φ ψ e) t v = state (publicWord φ ψ e) t w) :
    history t (privateWord φ ψ e i v) = history t (privateWord φ ψ e i w) := by
  have hm := (Prod.mk.inj (Prod.mk.inj h).2).1
  have hp : ∀ j < t, v.2 j = w.2 j := fun j hj ↦ congrFun (Prod.mk.inj h).1 ⟨j.val,hj⟩
  funext j
  let l : Fin n := ⟨j.val,j.isLt.trans t.isLt⟩
  have hl : l < t := j.isLt
  have hx : e v.1 v.2 l = e w.1 w.2 l := by
    rw [hm]
    exact he _ _ _ _ (fun a _ ha ↦ hp a (ha.trans hl))
  change (symbol φ ψ (e v.1 v.2 l) (v.2 l)).2 i = (symbol φ ψ (e w.1 w.2 l) (w.2 l)).2 i
  rw [hx,hp l hl]

variable [Fintype I] [Fintype Y] [Fintype Z] [∀ i, Fintype (Yp i)]
  [∀ i, Fintype (Zp i)] [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]
  (μ : ProbDist (Bundle Z Zp))

theorem private_noise_bound (he : Causal true e) (i : I) :
    let P := sampleLaw M μ n
    let C := publicWord φ ψ e
    (∑ t, Hc P (fun w ↦ (w.2 t).2 i) (state C t)) ≤
      Hc P (privateWord φ ψ e i) (fun w ↦ (w.1 i,C w)) := by
  intro P C
  rw [Hc_pi_chain]
  refine sum_le_sum fun t _ ↦ ?_
  have eq : Hc P (fun w ↦ (w.2 t).2 i) (state C t) =
      Hc P (fun w ↦ privateWord φ ψ e i w t) (state C t) := by
    apply swapCond P (fun _ _ ↦ Iff.rfl)
    intro v w h
    change _ ↔ ψ i ((e v.1 v.2 t).2 i) ((v.2 t).2 i) =
      ψ i ((e w.1 w.2 t).2 i) ((w.2 t).2 i)
    rw [stateInput φ ψ he t v w h,Equiv.apply_eq_iff_eq]
  rw [eq]
  apply drop
  intro v w h
  have hm := Prod.mk.inj (Prod.mk.inj h).2
  exact Prod.ext (pastPrivate φ ψ he i t v w h) (Prod.ext (congrFun hm.1 i) hm.2)

end
end InfoTheory.PaperProofs.Dmbc
