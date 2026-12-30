import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunPlan

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

theorem plan_of_alternating_chain {N T : ℕ} {s e : Fin N → Bool} (l : List (Fin N))
    (hs : l.Pairwise (· < ·)) (hc : l.IsChain (fun a b => s a ≠ s b))
    (he : ∀ i ∈ l, e i = false) (hlen : T + 1 ≤ l.length) :
    Nonempty (SlotPlan T s e) := by
  by_cases hT : T = 0
  · subst T
    exact ⟨⟨Fin.elim0, fun a => a.elim0, fun t => t.elim0, fun t => t.elim0⟩⟩
  have hz : 0 < l.length := by omega
  let start := if s (l[0]) then 1 else 0
  have hstart : start ≤ 1 := by
    dsimp [start]
    split <;> omega
  have hbase : s (l[start]'(by omega)) = false := by
    by_cases h : s (l[0]) = true
    · have hlen' : 1 < l.length := by omega
      have hn : s (l[0]) ≠ s (l[1]) :=
        (List.isChain_iff_getElem.mp hc) 0 (by omega)
      have hv : s (l[1]) = false := by cases v : s (l[1]) <;> simp_all
      simpa [start, h] using hv
    · have hv : s (l[0]) = false := by cases hi : s (l[0]) <;> simp_all
      simp [start, hv]
  have howner (n : ℕ) (hn : start + n < l.length) :
      s (l[start + n]) = decide (n % 2 = 1) := by
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      have hp := ih (by omega)
      have hc' : s (l[start+n]'(by omega)) ≠ s (l[start+(n+1)]) :=
        (List.isChain_iff_getElem.mp hc) (start+n) (by omega)
      rw [hp] at hc'
      cases hq : s (l[start+(n+1)]) <;>
        by_cases hv : n % 2 = 1 <;> simp_all <;> omega
  refine ⟨⟨fun t => l[start + t.val]'(by omega), ?_, ?_, ?_⟩⟩
  · intro a b hab
    exact List.pairwise_iff_getElem.mp hs _ _ (by omega) (by omega) (by omega)
  · intro t
    exact howner t.val (by omega)
  · intro t
    exact he _ (List.getElem_mem _)

theorem plan_of_run_count {N T : ℕ} (s e : Fin N → Bool)
    (h : T + 1 ≤ runCount (deliveredSpeakers s e)) : Nonempty (SlotPlan T s e) :=
  plan_of_alternating_chain (runStartSlots s e) (runStartSlots_sorted s e)
    (runStartSlots_alternates s e) (runStartSlots_delivered s e)
    ((runStartSlots_count s e).symm ▸ h)

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
