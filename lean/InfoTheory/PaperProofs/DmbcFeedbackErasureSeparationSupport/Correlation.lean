import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Closure
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardParity

namespace InfoTheory.PaperProofs.Dmbc
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
noncomputable section
variable {I Z : Type} [Fintype I] [Fintype Z] {Zp : I → Type} [∀ i, Fintype (Zp i)]
  (μ : ProbDist (Bundle Z Zp))

abbrev total := T (base μ proj)

lemma total_bound {a} (ha : a ∈ auxSet μ) : T a ≤ total μ := by
  obtain ⟨U,_,P,_,_,hx,hi⟩ := tuple_repr μ proj ha
  have h := condTuple P (fun w ↦ w.1.2) (fun w ↦ (w.2,w.1.1))
  rw [← hx] at h
  have e := sum_congr (s₁ := univ) rfl (fun i _ ↦ hi i)
  rw [sum_sub_distrib] at e
  unfold total T
  unfold proj at e h ⊢
  linarith

lemma total_nonneg : 0 ≤ total μ := by
  simpa [T] using total_bound μ (tuples_zero μ proj)

lemma linear_bound {a} (ha : a ∈ auxSet μ) :
    T a ≤ ((Fintype.card I:ℝ) - 1) * a.1 := by
  have h := sum_le_sum (s := univ) (fun i _ ↦ ((aux_bounds μ ha).2 i).2)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  unfold T
  linarith

def others (j : I) (x : Bundle Z Zp) := fun i : {i // i ≠ j} ↦ x.2 i.val
def omitPrice (j : I) := Hc μ (others j) Prod.fst

theorem omit_aux (j : I) : ∃ a ∈ auxSet μ, a.1 = omitPrice μ j ∧ T a = total μ := by
  let v := others (Z := Z) (Zp := Zp) j
  let c := fun w : Bundle Z Zp ↦ (v w,w.1)
  let f := fun i (w : Bundle Z Zp) ↦ w.2 i
  have ha := hc_mem_tuples μ Prod.fst Prod.snd μ (map_id' μ) v (@proj I Zp)
  refine ⟨_,ha,?_,?_⟩
  · change Hc μ Prod.snd Prod.fst - Hc μ Prod.snd c = Hc μ v Prod.fst
    have h : Hc μ (fun w ↦ (w.2,v w)) Prod.fst = Hc μ Prod.snd Prod.fst := by
      apply swapCond μ (fun _ _ ↦ Iff.rfl)
      intro x y _
      rw [Prod.mk.injEq]
      exact and_iff_left_of_imp fun he ↦ funext fun i ↦ congrFun he i.val
    rw [Hc_chain] at h
    unfold c
    linarith
  · have ht : (∑ i, Hc μ (f i) c) = Hc μ Prod.snd c := by
      rw [sum_eq_single j]
      · apply swapCond μ (fun _ _ ↦ Iff.rfl)
        intro x y h
        constructor
        · intro he
          funext i
          by_cases e : i = j
          · subst i; exact he
          exact congrFun (Prod.mk.inj h).1 ⟨i,e⟩
        · exact fun he ↦ congrFun he j
      · intro i _ hij
        rw [Hc_eq,sub_eq_zero]
        apply fiberEq
        intro x y
        rw [Prod.mk.injEq]
        exact and_iff_right_of_imp fun he ↦ congrFun (Prod.mk.inj he).1 ⟨i,hij⟩
      · simp
    have b := base_eq μ Prod.fst Prod.snd (@proj I Zp)
    change base (μ.map id) _ = _ at b
    rw [map_id'] at b
    unfold total T
    rw [b]
    change (∑ i, (Hc μ (f i) Prod.fst - Hc μ (f i) c)) -
      (Hc μ Prod.snd Prod.fst - Hc μ Prod.snd c) =
      (∑ i, Hc μ (f i) Prod.fst) - Hc μ Prod.snd Prod.fst
    rw [sum_sub_distrib,ht]
    ring

end
end InfoTheory.PaperProofs.Dmbc
