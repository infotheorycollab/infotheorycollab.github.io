import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordStream
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordThinning
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordPrefix

/-! Every finite prefix of the infinite Markov law has the discrete
probabilities already used for stack means. -/

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

theorem markovWordPMF_snoc {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (w : Fin (n + 1) → Fin s) :
    markovWordPMF M (n + 1) i (Fin.snoc w j) =
      markovWordPMF M n i w * ENNReal.ofReal (M.P (w (Fin.last n)) j) := by
  by_cases hw : w 0 = i
  · have hW : w = Fin.cons i (Fin.tail w) := by rw [← hw, Fin.cons_self_tail]
    conv_lhs => rw [hW, ← Fin.cons_snoc_eq_snoc_cons, markovWordPMF_cons, markovSuffixPMF_snoc]
    have hLast : (List.ofFn (Fin.tail w)).getLastD i = w (Fin.last n) := by
      have hLast' : (List.ofFn w).getLastD i = w (Fin.last n) := by
        rw [List.ofFn_succ_last, List.getLastD_concat]
      rw [List.ofFn_succ, hw, List.getLastD_cons] at hLast'
      exact hLast'
    have hInit : markovWordPMF M n i w = markovSuffixPMF M n i (Fin.tail w) := by
      conv_lhs => rw [hW, markovWordPMF_cons]
    rw [hLast, hInit]
  · rw [markovWordPMF_eq_zero_of_head_ne M i hw, zero_mul]
    apply markovWordPMF_eq_zero_of_head_ne M i
    have hHead : (Fin.snoc w j : Fin (n + 2) → Fin s) 0 = w 0 :=
      Fin.snoc_castSucc (α := fun _ : Fin (n + 2) => Fin s) j w 0
    rw [hHead]
    exact hw

/-- The whole-word path law gives the exact finite word probabilities. -/
theorem markovWordStream_prefix_mass {s : ℕ} (M : PosMarkov s) (i : Fin s) (n : ℕ)
    (w : Fin (n + 1) → Fin s) :
    markovWordStreamLaw M i {x | ∀ k : Fin (n + 1), x k.val = w k} = markovWordPMF M n i w := by
  induction n with
  | zero =>
    have hEvent : {x : ℕ → Fin s | ∀ k : Fin 1, x k.val = w k} =
        (fun x : ℕ → Fin s => x 0) ⁻¹' {w 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => h 0, fun h k => (Fin.eq_zero k).symm ▸ h⟩
    rw [hEvent, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      markovWordStreamLaw_initial]
    by_cases hw : w 0 = i
    · have hEq : w = Fin.cons i Fin.elim0 := by
        funext k
        exact Fin.cases (by simpa using hw) (fun l => l.elim0) k
      rw [hEq, markovWordPMF_cons, markovSuffixPMF]
      simp
    · rw [markovWordPMF_eq_zero_of_head_ne M i hw, Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [Ne.symm hw]
  | succ n ih =>
    let j := w (Fin.last (n + 1))
    let v := Fin.init w
    have hSnoc : Fin.snoc v j = w := Fin.snoc_init_self w
    let A : Set (MarkovHistory s n) := {h | ∀ k : Fin (n + 1),
      h ⟨k.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp k.isLt)⟩ = v k}
    have hA : MeasurableSet A := by
      rw [show A = ⋂ k : Fin (n + 1), (fun h : MarkovHistory s n =>
        h ⟨k.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp k.isLt)⟩) ⁻¹' {v k} by ext h; simp [A]]
      exact MeasurableSet.iInter fun k => measurable_pi_apply _ (measurableSet_singleton _)
    have hEnd (h : MarkovHistory s n) (hx : h ∈ A) :
        h ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = v (Fin.last n) := hx (Fin.last n)
    have hEvent : {x : ℕ → Fin s | ∀ k : Fin (n + 2), x k.val = w k} =
        {x | (frestrictLe n x : MarkovHistory s n) ∈ A ∧ x (n + 1) = j} := by
      ext x
      change (∀ k : Fin (n + 2), x k.val = w k) ↔
        (∀ k : Fin (n + 1), x k.val = v k) ∧ x (n + 1) = j
      refine ⟨fun hx => ⟨fun k => hx k.castSucc, hx (Fin.last (n + 1))⟩, fun hx k => ?_⟩
      exact Fin.lastCases hx.2 (fun l => hx.1 l) k
    rw [hEvent, markovWordStreamLaw_next_event M i _ j n A hA hEnd]
    change ENNReal.ofReal (M.P (v (Fin.last n)) j) *
      markovWordStreamLaw M i {x | ∀ k : Fin (n + 1), x k.val = v k} = _
    rw [ih v, ← hSnoc, markovWordPMF_snoc, mul_comm]

/-- As a measure, the finite prefix is exactly the corresponding finite PMF. -/
theorem markovWordStream_prefix_map {s : ℕ} (M : PosMarkov s) (i : Fin s) (n : ℕ) :
    (markovWordStreamLaw M i).map (fun (x : ℕ → Fin s) (k : Fin (n + 1)) => x k.val) =
      (markovWordPMF M n i).toMeasure := by
  have hm : Measurable (fun (x : ℕ → Fin s) (k : Fin (n + 1)) => x k.val) :=
    Measurable.of_eval fun k => measurable_pi_apply k.val
  refine Measure.ext_of_singleton fun w => ?_
  rw [Measure.map_apply hm (measurableSet_singleton w),
    PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w)]
  have hEq : (fun (x : ℕ → Fin s) (k : Fin (n + 1)) => x k.val) ⁻¹' {w} =
      {x : ℕ → Fin s | ∀ k : Fin (n + 1), x k.val = w k} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
  rw [hEq, markovWordStream_prefix_mass]

/-- The first `n` letters after the initial letter of a stream. -/
def observedSuffix {s : ℕ} (n : ℕ) (w : ℕ → Fin s) : Fin n → Fin s :=
  fun k => w (k.val + 1)

theorem measurable_observedSuffix {s : ℕ} (n : ℕ) :
    Measurable (observedSuffix (s := s) n) :=
  Measurable.of_eval fun k => measurable_pi_apply (k.val + 1)

/-- The sampled stream has the exact finite suffix marginal. -/
theorem markovWordStream_suffix_map {s : ℕ} (M : PosMarkov s) (i : Fin s) (n : ℕ) :
    (markovWordStreamLaw M i).map (observedSuffix n) = (markovSuffixPMF M n i).toMeasure := by
  let full (w : ℕ → Fin s) (k : Fin (n + 1)) := w k.val
  have hFull : Measurable full := Measurable.of_eval fun k => measurable_pi_apply k.val
  have hTail : Measurable (Fin.tail : (Fin (n + 1) → Fin s) → Fin n → Fin s) :=
    Measurable.of_eval fun k => measurable_pi_apply k.succ
  change (markovWordStreamLaw M i).map (Fin.tail ∘ full) = _
  rw [← Measure.map_map hTail hFull, markovWordStream_prefix_map, PMF.toMeasure_map (Fin.tail : (Fin (n + 1) → Fin s) → Fin n → Fin s) _ hTail,
    markovWordPMF, PMF.map_comp]
  have hId : (Fin.tail : (Fin (n + 1) → Fin s) → Fin n → Fin s) ∘ Fin.cons i = id := by
    funext w
    exact Fin.tail_cons (α := fun _ : Fin (n + 1) => Fin s) i w
  rw [hId, PMF.map_id]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
