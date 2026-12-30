import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.MessageDeletion

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {M m l : ℕ}

abbrev Trace (n : ℕ) := Fin n → Obs

def prefixEncoder (m l : ℕ) (E : FeedbackEncoder M (m+l)) : FeedbackEncoder M m :=
  fun t => E (t.castAdd l)

def residualEncoder (E : FeedbackEncoder M (m+l)) (z : Trace m) : FeedbackEncoder M l :=
  fun t i w => E (t.natAdd m) i (Fin.append (Prod.snd ∘ z) w)

def residualDecoder (D : Decoder M (m+l)) (z : Trace m) : Decoder M l :=
  fun y => D (Fin.append (Prod.fst ∘ z) y)

theorem first_trace (z : Trace m) (w : Trace l) (t : Fin m) :
    history (Fin.append z w) (t.castAdd l) = history z t := by
  funext k
  exact Fin.append_left z w (⟨k.val,k.isLt.trans t.isLt⟩ : Fin m)

theorem last_trace (z : Trace m) (w : Trace l) (t : Fin l) :
    Prod.snd ∘ history (Fin.append z w) (t.natAdd m) =
      Fin.append (Prod.snd ∘ z) (Prod.snd ∘ history w t) := by
  funext k
  refine Fin.addCases (m:=m) (n:=t.val) ?_ ?_ k
  · intro i
    rw [Fin.append_left]
    exact congrArg Prod.snd (Fin.append_left z w i)
  · intro i
    rw [Fin.append_right]
    exact congrArg Prod.snd (Fin.append_right z w (⟨i.val,i.isLt.trans t.isLt⟩ : Fin l))

theorem append_output (z : Trace m) (w : Trace l) :
    Prod.fst ∘ Fin.append z w = Fin.append (Prod.fst ∘ z) (Prod.fst ∘ w) := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp
  · intro i
    simp

theorem trace_factor (p q : ℝ) (E : FeedbackEncoder M (m+l)) (i : Fin M)
    (z : Trace m) (w : Trace l) :
    path (observed p q E i) (Fin.append z w) =
      path (observed p q (prefixEncoder m l E) i) z *
      path (observed p q (residualEncoder E z) i) w := by
  unfold path
  rw [Fin.prod_univ_add]
  simp only [observed,first_trace,last_trace,Fin.append_left,Fin.append_right,
    prefixEncoder,residualEncoder]

theorem residual_error (p q : ℝ) (m l : ℕ) (E : FeedbackEncoder M (m+l))
    (D : Decoder M (m+l)) (i : Fin M) :
    messageError p q E D i = ∑ z : Trace m,
      path (observed p q (prefixEncoder m l E) i) z *
        messageError p q (residualEncoder E z) (residualDecoder D z) i := by
  rw [← observed_error,← Equiv.sum_comp (Fin.appendEquiv m l),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← observed_error,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (if D (Prod.fst ∘ Fin.append z w) ≠ i then path (observed p q E i) (Fin.append z w)
    else 0) = _
  rw [trace_factor,append_output,mul_ite,mul_zero]
  rfl

end
open Lean Elab Command in
run_cmd do
  for result in #[``trace_factor,``residual_error,``first_trace,``last_trace,``append_output] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {M n L : ℕ} {p q : ℝ}

theorem observed_nonneg (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (E : FeedbackEncoder M n) (i : Fin M) (z : Trace n) :
    0 ≤ path (observed p q E i) z :=
  Finset.prod_nonneg fun _ _ => (trueStep_pos hp hq _ _).le

theorem observed_mass (p q : ℝ) (E : FeedbackEncoder M n) (i : Fin M) :
    ∑ z, path (observed p q E i) z = 1 := by
  apply path_mass
  intro t x
  unfold observed
  cases E t i (Prod.snd ∘ x) <;> simp [trueStep,Fintype.sum_prod_type] <;> ring

theorem row_error_nonneg (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (E : FeedbackEncoder M n) (D : Decoder M n) (i : Fin M) :
    0 ≤ messageError p q E D i := by
  rw [← observed_error]
  exact Finset.sum_nonneg fun z _ => by split; exact observed_nonneg hp hq _ _ _; exact le_rfl

theorem subcode_row (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (E : FeedbackEncoder M n) (D : Decoder M n) (e : Fin L ↪ Fin M) (hL : 0 < L) :
    ∃ E' : FeedbackEncoder L n, ∃ D' : Decoder L n,
      ∀ i, messageError p q E' D' i ≤ messageError p q E D (e i) := by
  classical
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let E' : FeedbackEncoder L n := fun t i => E t (e i)
  let D' : Decoder L n := fun y => Function.invFun e (D y)
  refine ⟨E',D',fun i => ?_⟩
  rw [← observed_error,← observed_error]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : D (Prod.fst ∘ z) = e i
  · have he : D' (Prod.fst ∘ z) = i := by
      unfold D'
      rw [h,Function.leftInverse_invFun e.injective]
    simp [h,he]
  · rw [if_pos h]
    split
    · exact le_rfl
    · exact observed_nonneg hp hq E _ _

def residualList (p q : ℝ) (L : ℕ) (E : FeedbackEncoder M n) (D : Decoder M n) :=
  Finset.univ.filter (fun i => messageError p q E D i < noisyMinError p q n L)

theorem residual_list_bound (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (E : FeedbackEncoder M n) (D : Decoder M n) (hL : 0 < L) :
    (residualList p q L E D).card < L := by
  classical
  by_contra! h
  let S := residualList p q L E D
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin L) ≤ Fintype.card ↥S by simpa [S] using h)
  let e := f.trans (Function.Embedding.subtype _)
  obtain ⟨E',D',he⟩ := subcode_row hp hq E D e hL
  have h₀ (i) : messageError p q E' D' i < noisyMinError p q n L :=
    (he i).trans_lt (Finset.mem_filter.mp (f i).property).2
  apply (noisyMin_le_code E' D').not_gt
  change 1/(L:ℝ) * ∑ i, messageError p q E' D' i < noisyMinError p q n L
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h₀ i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [one_div,← div_eq_inv_mul,div_lt_iff₀ (by positivity),mul_comm]
  exact hs

end
open Lean Elab Command in
run_cmd do
  for result in #[``observed_mass,``subcode_row,``residual_list_bound,``observed_nonneg,
    ``row_error_nonneg] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
