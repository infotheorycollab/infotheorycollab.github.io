import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuadrantBridge
import Lean.Util.CollectAxioms

/-! The stationary empty-state balance sees only the empty state and the
two ways to have a single packet before the service decision. -/

open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem empty_arrival_mass (A2 A3 : PMF ℕ) (m n : ℕ) :
    (A2.bind fun i => A3.bind fun j => PMF.pure (m+i,n+j)) (0,0) =
      if m = 0 ∧ n = 0 then A2 0 * A3 0 else 0 := by
  have hadd (a b : ℕ) : 0 = a+b ↔ a=0 ∧ b=0 := by omega
  simp only [PMF.bind_apply,PMF.pure_apply,Prod.mk.injEq,hadd]
  rw [tsum_eq_single 0]
  · rw [tsum_eq_single 0]
    · by_cases h : m = 0 ∧ n = 0 <;> simp [h]
    · intro j hj
      simp [hj]
  · intro i hi
    simp [hi]

private theorem empty_slot_mass (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) :
    alohaSlotLaw P A2 A3 q (0,0) =
      (if q = (0,0) then 1 else 0) * (A2 0 * A3 0) +
      (if q = (1,0) then ENNReal.ofReal P.r2 else 0) * (A2 0 * A3 0) +
      (if q = (0,1) then ENNReal.ofReal P.r3 else 0) * (A2 0 * A3 0) := by
  change ((alohaDepartureLaw P q).bind fun d =>
      A2.bind fun i => A3.bind fun j => PMF.pure
        ((q.1 - if d = 1 then 1 else 0) + i, (q.2 - if d = 2 then 1 else 0) + j)) (0,0) = _
  rw [PMF.bind_apply,tsum_fintype,Fin.sum_univ_three]
  simp only [empty_arrival_mass]
  have w₀ : alohaDepartureLaw P (0,0) 0 = 1 := by
    change ENNReal.ofReal (1-(alohaDepartureProb2 P (0,0)+alohaDepartureProb3 P (0,0))) = 1
    norm_num [alohaDepartureProb2,alohaDepartureProb3]
  have w₁ : alohaDepartureLaw P (0,0) 1 = 0 := by
    change ENNReal.ofReal (alohaDepartureProb2 P (0,0)) = 0
    simp [alohaDepartureProb2]
  have w₂ : alohaDepartureLaw P (0,0) 2 = 0 := by
    change ENNReal.ofReal (alohaDepartureProb3 P (0,0)) = 0
    simp [alohaDepartureProb3]
  have h₁ : alohaDepartureLaw P (1,0) 1 = ENNReal.ofReal P.r2 := by
    change ENNReal.ofReal (alohaDepartureProb2 P (1,0)) = ENNReal.ofReal P.r2
    simp [alohaDepartureProb2]
  have h₂ : alohaDepartureLaw P (0,1) 2 = ENNReal.ofReal P.r3 := by
    change ENNReal.ofReal (alohaDepartureProb3 P (0,1)) = ENNReal.ofReal P.r3
    simp [alohaDepartureProb3]
  rcases q with ⟨x,y⟩
  by_cases h00 : (x,y) = ((0,0) : ℕ × ℕ)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h00
    norm_num [w₀,w₁,w₂]
  by_cases h10 : (x,y) = ((1,0) : ℕ × ℕ)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h10
    norm_num [h₁]
  by_cases h01 : (x,y) = ((0,1) : ℕ × ℕ)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h01
    norm_num [h₂]
  have hn0 : ¬(x = 0 ∧ y = 0) := fun h => h00 (Prod.ext h.1 h.2)
  have hn2 : ¬(x-1 = 0 ∧ y = 0) := by
    rintro ⟨hx,hy⟩
    have h : x = 0 ∨ x = 1 := by omega
    rcases h with h | h
    · exact h00 (Prod.ext h hy)
    · exact h10 (Prod.ext h hy)
  have hn3 : ¬(x = 0 ∧ y-1 = 0) := by
    rintro ⟨hx,hy⟩
    have h : y = 0 ∨ y = 1 := by omega
    rcases h with h | h
    · exact h00 (Prod.ext hx h)
    · exact h01 (Prod.ext hx h)
  norm_num [h00,h10,h01,hn0,hn2,hn3]

theorem aloha_stationary_empty_balance (P : Params3) (π : PMF (ℕ × ℕ))
    (A2 A3 : PMF ℕ) (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) :
    (π (0,0)).toReal =
      ((π (0,0)).toReal + P.r2*(π (1,0)).toReal + P.r3*(π (0,1)).toReal) *
        ((A2 0).toReal * (A3 0).toReal) := by
  have hstat : π.bind (alohaSlotLaw P A2 A3) = π := by
    have hslot : alohaAccessBitSlotLaw P A2 A3 = alohaSlotLaw P A2 A3 :=
      funext (aloha_access_bit_slot_eq P A2 A3)
    exact hslot ▸ hinv
  have hmass : π (0,0) =
      π (0,0) * (A2 0 * A3 0) +
      π (1,0) * (ENNReal.ofReal P.r2 * (A2 0 * A3 0)) +
      π (0,1) * (ENNReal.ofReal P.r3 * (A2 0 * A3 0)) := by
    nth_rw 1 [← hstat]
    rw [PMF.bind_apply]
    let C : Finset (ℕ × ℕ) := {(0,0),(1,0),(0,1)}
    rw [tsum_eq_sum (s := C)]
    · simp [C,empty_slot_mass,add_assoc]
    · intro q hq
      have hq0 : q ≠ (0,0) := fun h => hq (by simp [C,h])
      have hq1 : q ≠ (1,0) := fun h => hq (by simp [C,h])
      have hq2 : q ≠ (0,1) := fun h => hq (by simp [C,h])
      simp [empty_slot_mass,hq0,hq1,hq2]
  have h2 := ENNReal.ofReal_ne_top (r := P.r2)
  have h3 := ENNReal.ofReal_ne_top (r := P.r3)
  have hA := ENNReal.mul_ne_top (A2.apply_ne_top 0) (A3.apply_ne_top 0)
  have hfin0 := ENNReal.mul_ne_top (π.apply_ne_top (0,0)) hA
  have hfin2 := ENNReal.mul_ne_top (π.apply_ne_top (1,0)) (ENNReal.mul_ne_top h2 hA)
  have hfin3 := ENNReal.mul_ne_top (π.apply_ne_top (0,1)) (ENNReal.mul_ne_top h3 hA)
  have hr := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin0,hfin2⟩) hfin3,
      ENNReal.toReal_add hfin0 hfin2] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal P.r2_pos.le,
    ENNReal.toReal_ofReal P.r3_pos.le] at hr
  linear_combination hr

open Lean Elab Command in
run_cmd do
  let n := ``aloha_stationary_empty_balance
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
