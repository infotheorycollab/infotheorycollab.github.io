import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovRenewalBound
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovFirstHitBlocks

/-! Decomposition of the actual Markov renewal series by its terminal
state, its first hit of that state and the subsequent return excursions. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private def pathOfEnd {α : Type*} : (α × List α) ⊕ Unit → List α
  | .inl (a, w) => w ++ [a]
  | .inr _ => []

private def pathEndEquiv (α : Type*) : (α × List α) ⊕ Unit ≃ List α :=
  Equiv.ofBijective pathOfEnd (by
    refine ⟨?_, ?_⟩
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          change a.2 ++ [a.1] = b.2 ++ [b.1] at h
          simp only [← List.concat_eq_append] at h
          obtain ⟨ha, hb⟩ := List.concat_inj.mp h
          exact congrArg Sum.inl (Prod.ext hb ha)
        | inr b => simp [pathOfEnd] at h
      | inr a =>
        cases b with
        | inl b => simp [pathOfEnd] at h
        | inr b => cases a; cases b; rfl
    · intro w
      by_cases hn : w = []
      · exact ⟨Sum.inr (), hn.symm⟩
      · exact ⟨Sum.inl (w.getLast hn, w.dropLast), List.dropLast_concat_getLast hn⟩)

set_option maxHeartbeats 600000 in
/-- The full renewal sum includes its time-zero term and the positive
endpoint path sums over all terminal states. -/
theorem renewalSeries_eq_endpoint_sums {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (hf : IsExpDecayReward f) (i : Fin s) (x : ℝ) :
    renewalSeries M f i x = f i x + ∑ j, ∑' w : List (Fin s),
      transitionPathProduct M i (w ++ [j]) * f j (x - markovWalkCost M i (w ++ [j])) := by
  let F := markovPathReward M f i x
  let e := pathEndEquiv (Fin s)
  obtain ⟨hAbs, hSeries⟩ := renewalSeries_eq_path_tsum M f hf i x
  have hS : Summable F := Summable.of_norm (by simpa only [F, Real.norm_eq_abs] using hAbs)
  have hE : Summable (fun u => F (e u)) := e.summable_iff.mpr hS
  have hInl : Summable (fun u : Fin s × List (Fin s) => F (e (.inl u))) :=
    hE.comp_injective Sum.inl_injective
  have hInr : Summable (fun u : Unit => F (e (.inr u))) := hE.comp_injective Sum.inr_injective
  have hSlice (j : Fin s) : Summable (fun w : List (Fin s) => F (e (Sum.inl (j, w)))) :=
    hInl.comp_injective fun u v h => (Prod.mk.inj h).2
  have hZero : F [] = f i x := by simp [F, markovPathReward, transitionPathProduct, markovWalkCost]
  have hEnd (j : Fin s) (w : List (Fin s)) :
      F (w ++ [j]) = transitionPathProduct M i (w ++ [j]) *
        f j (x - markovWalkCost M i (w ++ [j])) := by
    simp only [F, markovPathReward, List.getLastD_concat]
  calc
    _ = ∑' w, F w := hSeries
    _ = ∑' u, F (e u) := (Equiv.tsum_eq e F).symm
    _ = (∑' u : Fin s × List (Fin s), F (e (.inl u))) + (∑' u : Unit, F (e (.inr u))) :=
      Summable.tsum_sum hInl hInr
    _ = _ := by
      rw [hInl.tsum_prod' hSlice,
        tsum_fintype (fun j : Fin s => ∑' w : List (Fin s), F (e (.inl (j, w)))),
        tsum_fintype (fun u : Unit => F (e (.inr u)))]
      change (∑ j, ∑' w : List (Fin s), F (w ++ [j])) + (∑ _ : Unit, F []) = _
      simp only [hZero, hEnd, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul,
        add_comm (f i x)]

/-- The actual Markov renewal series reindexes into first-hit weights
times the independent return weights, with their exact additive costs. -/
theorem renewalSeries_eq_hitReturn_sums {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (hf : IsExpDecayReward f) (i : Fin s) (x : ℝ) :
    renewalSeries M f i x = f i x + ∑ j, ∑' u : ReturnInterior j × List (ReturnInterior j),
      (transitionPathProduct M i (u.1.val ++ [j]) *
        (u.2.map (fun w => transitionPathProduct M j (w.val ++ [j]))).prod) *
      f j (x - (markovWalkCost M i (u.1.val ++ [j]) +
        (u.2.map (fun w => markovWalkCost M j (w.val ++ [j]))).sum)) := by
  rw [renewalSeries_eq_endpoint_sums M f hf i x]
  simp_rw [positivePathReward_tsum_eq_hitReturn]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
