import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ErasurePatterns

/-! Monotonicity from the finite three-outcome coupling at each coordinate. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset Set
open scoped BigOperators Classical
open CssStabilizerGvBarriers

private theorem sum_indicator_prod_marginal {ι α β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (g : α → β) (w : α → ℝ) (Q : (ι → β) → Prop) :
    (∑ u : ι → α, if Q (fun i => g (u i)) then ∏ i, w (u i) else 0)
      = ∑ e : ι → β, if Q e then ∏ i, ∑ a : {a : α // g a = e i}, w a.val else 0 := by
  classical
  let G (u : ι → α) := fun i => g (u i)
  rw [← Fintype.sum_fiberwise G]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hval (u : {u : ι → α // G u = e}) : (fun i => g (u.val i)) = e := u.property
  simp_rw [hval]
  by_cases h : Q e
  · simp only [h, if_true]
    let E : {u : ι → α // G u = e} ≃ ∀ i, {a : α // g a = e i} :=
      { toFun := fun u i => ⟨u.val i, congrFun u.property i⟩
        invFun := fun u => ⟨fun i => (u i).val, funext fun i => (u i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.sum_equiv E _ _ (fun _ => rfl)).trans
      (Fintype.prod_sum (fun (i : ι) (a : {a : α // g a = e i}) => w a.val)).symm
  · simp [h]

private def couplingMass (p q : ℝ) (a : Fin 3) : ℝ :=
  if a = 0 then p else if a = 1 then q-p else 1-q

private def couplingLow (a : Fin 3) : Bool := decide (a = 0)

private def couplingHigh (a : Fin 3) : Bool := decide (a ≠ 2)

private theorem couplingMass_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) (a : Fin 3) :
    0 ≤ couplingMass p q a := by
  unfold couplingMass
  split_ifs <;> linarith

private theorem couplingLow_marginal (p q : ℝ) (b : Bool) :
    (∑ a : {a : Fin 3 // couplingLow a = b}, couplingMass p q a.val)
      = if b then p else 1-p := by
  classical
  rw [show (Finset.univ : Finset {a : Fin 3 // couplingLow a = b}) =
      Finset.univ.subtype (fun a : Fin 3 => couplingLow a = b) by ext; simp,
    Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  cases b <;> simp [couplingMass, couplingLow, Fin.sum_univ_succ] <;> ring

private theorem couplingHigh_marginal (p q : ℝ) (b : Bool) :
    (∑ a : {a : Fin 3 // couplingHigh a = b}, couplingMass p q a.val)
      = if b then q else 1-q := by
  classical
  rw [show (Finset.univ : Finset {a : Fin 3 // couplingHigh a = b}) =
      Finset.univ.subtype (fun a : Fin 3 => couplingHigh a = b) by ext; simp,
    Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  cases b <;> simp [couplingMass, couplingHigh, Fin.sum_univ_succ] <;> ring

theorem extrinsicExit_monotone {n : ℕ} (C : BitSubspace n) (i : Fin n) :
    MonotoneOn (extrinsicExit C i) (Icc 0 1) := by
  classical
  intro p hp q hq hpq
  have hl := sum_indicator_prod_marginal (ι := OtherCoord i)
    couplingLow (couplingMass p q) (extrinsicFailure C i)
  have hh := sum_indicator_prod_marginal (ι := OtherCoord i)
    couplingHigh (couplingMass p q) (extrinsicFailure C i)
  have hl' : (∑ u : OtherCoord i → Fin 3, if extrinsicFailure C i (fun k => couplingLow (u k)) then
      ∏ k, couplingMass p q (u k) else 0) = extrinsicExit C i p := by
    rw [hl]; unfold extrinsicExit
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · unfold erasureMass; exact Finset.prod_congr rfl fun j _ => by convert couplingLow_marginal p q (e j)
    · rfl
  have hh' : (∑ u : OtherCoord i → Fin 3, if extrinsicFailure C i (fun k => couplingHigh (u k)) then
      ∏ k, couplingMass p q (u k) else 0) = extrinsicExit C i q := by
    rw [hh]; unfold extrinsicExit
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · unfold erasureMass; exact Finset.prod_congr rfl fun j _ => by convert couplingHigh_marginal p q (e j)
    · rfl
  rw [← hl', ← hh']
  refine Finset.sum_le_sum fun u _ => ?_
  have hfail : extrinsicFailure C i (fun k => couplingLow (u k)) →
      extrinsicFailure C i (fun k => couplingHigh (u k)) := by
    apply extrinsicFailure_mono
    intro j hj
    have h : ∀ a : Fin 3, couplingHigh a = false → couplingLow a = false := by decide
    exact h (u j) hj
  split_ifs with hlo hhi hhi
  · exact le_rfl
  · exact (hhi (hfail hlo)).elim
  · exact Finset.prod_nonneg fun j _ => couplingMass_nonneg hp.1 hq.2 hpq (u j)
  · exact le_rfl

open Lean in
run_cmd do
  for name in #[``extrinsicExit_monotone] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
