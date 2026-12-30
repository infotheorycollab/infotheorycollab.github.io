import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Data.Finset.Lattice.Fold
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-! Transfer a limit along all integer dimensions to any dimensions tending to infinity. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set

/-- Every sequence of dimension-indexed inputs obeying the prescribed
limit law has a prescribed output limit. Given one reference input
sequence, the law also holds along any dimensions tending to infinity.

If the latter failed, take a sequence on which the output avoids one
filter neighborhood. At each dimension it visits, retain one such input.
Use the reference input in the dimensions the sequence misses. -/
theorem tendsto_varying_dimension {α β γ : Type*}
    {f : ℕ → α → β} {g : ℕ → α → γ} {l : Filter γ} {k : Filter β}
    {m : ℕ → ℕ} {sample baseline : ℕ → α}
    (hf : ∀ data : ℕ → α,
      Tendsto (fun n => g n (data n)) atTop l → Tendsto (fun n => f n (data n)) atTop k)
    (hBaseline : Tendsto (fun n => g n (baseline n)) atTop l)
    (hm : Tendsto m atTop atTop)
    (hSample : Tendsto (fun i => g (m i) (sample i)) atTop l) :
    Tendsto (fun i => f (m i) (sample i)) atTop k := by
  classical
  by_contra! h
  obtain ⟨A,hA,hBad⟩ := not_tendsto_iff_exists_frequently_notMem.1 h
  obtain ⟨ψ,hψ,hAvoid⟩ := exists_seq_forall_of_frequently hBad
  let M (i : ℕ) := m (ψ i)
  let data (n : ℕ) : α :=
    if hn : n ∈ Set.range M then sample (ψ (Classical.choose hn)) else baseline n
  have hM : Tendsto M atTop atTop := hm.comp hψ
  have hData : Tendsto (fun n => g n (data n)) atTop l := by
    apply tendsto_iff_forall_eventually_mem.2
    intro B hB
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((hSample.comp hψ).eventually_mem hB)
    let b := (Finset.range N).sup M + 1
    filter_upwards [hBaseline.eventually_mem hB,eventually_ge_atTop b] with n hBase hbn
    by_cases hn : n ∈ Set.range M
    · let i := Classical.choose hn
      have hi : M i = n := Classical.choose_spec hn
      have hNi : N ≤ i := by
        by_contra! h
        have hle : M i ≤ (Finset.range N).sup M := Finset.le_sup (Finset.mem_range.2 h)
        dsimp [b] at hbn
        omega
      change g n (data n) ∈ B
      unfold data
      rw [dif_pos hn]
      have hInput : g (M i) (sample (ψ i)) ∈ B := hN i hNi
      rwa [hi] at hInput
    · simpa only [data,dif_neg hn] using hBase
  obtain ⟨i,hi⟩ := ((hf data hData).comp hM).eventually_mem hA |>.exists
  have hI : M i ∈ Set.range M := Set.mem_range_self i
  let j := Classical.choose hI
  have hj : M j = M i := Classical.choose_spec hI
  have hmem : f (m (ψ j)) (sample (ψ j)) ∈ A := by
    change f (M j) (sample (ψ j)) ∈ A
    rw [hj]
    simpa only [Function.comp_apply,data,dif_pos hI] using hi
  exact hAvoid j hmem

open Lean in
run_cmd do
  for ax in ← collectAxioms ``tendsto_varying_dimension do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in varying-dimension transfer"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
