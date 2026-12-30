import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Partition
import InfoTheory.Known.Channels
import Mathlib.Tactic

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge
variable {X Y I J Z : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype Z]

/-- The actual row subchannel on a list of inputs. -/
abbrev rowChannel (W : DMC X Y) (e : J → X) : DMC J Y := dmcPrecomp W e

private theorem push_sum (P : ProbDist X) (f : X → J) (g : J → ℝ) :
    (∑ j, (P.map f).pmf j * g j) = ∑ x, P.pmf x * g (f x) := by
  classical
  change (∑ j, (∑ x, if f x = j then P.pmf x else 0) * g j) = _
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem rowChannel_mutualInfo (W : DMC X Y) (e : J → X) (P : ProbDist J) :
    (rowChannel W e).mutualInfo P = W.mutualInfo (P.map e) :=
  dmcPrecomp_mutualInfo_eq W P e

private theorem supported_input (P : ProbDist X) (e : J → X) (g : X → J)
    (hs : ∀ x, e (g x) ≠ x → P.pmf x = 0) :
    (P.map g).map e = P := by
  classical
  have he (x : X) : ((P.map g).map e).pmf x = P.pmf x := by
    calc
      _ = ∑ j, (P.map g).pmf j * (if e j = x then (1:ℝ) else 0) := by
        simp [ProbDist.map, mul_ite]
      _ = ∑ y, P.pmf y * (if e (g y) = x then (1:ℝ) else 0) :=
        push_sum P g (fun j => if e j = x then 1 else 0)
      _ = ∑ y, P.pmf y * (if y = x then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : e (g y) = y
        · rw [hy]
        · rw [hs y hy, zero_mul, zero_mul]
      _ = _ := by simp [mul_ite]
  exact (show ∀ a b : ProbDist X, a.pmf = b.pmf → a = b by
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ h
    change a = b at h
    subst b
    rfl) _ _ (funext he)

omit [Fintype I] in
theorem cellCapacity_le_rowChannel (W : DMC X Y) (label : X → I) (i : I)
    (e : J → X) (g : X → J) (h : ∀ x, label x = i → e (g x) = x) :
    cellCapacity W label i ≤ (rowChannel W e).capacity := by
  apply Real.sSup_le _ (Known.capacity_nonneg _)
  rintro _ ⟨P, hP, rfl⟩
  have H := Known.mutualInfo_le_capacity (rowChannel W e) (P.map g)
  rw [rowChannel_mutualInfo, supported_input P e g (fun x hx => hP x (mt (h x) hx))] at H
  exact H

/-- Disjoint pairs occupy the left summand and all other inputs are singletons. -/
theorem disjoint_pair_partition [Nonempty I] [Nonempty X] (W : DMC X Y)
    (e : ((I × Bool) ⊕ Z) ≃ X) :
    W.capacity ≤ log2 ((Fintype.card X : ℝ) -
      ∑ i, (2 - 2 ^ (rowChannel W (fun b => e (Sum.inl (i,b)))).capacity)) := by
  let label (x : X) : I ⊕ Z := Sum.map Prod.fst id (e.symm x)
  let g (x : X) : Bool := Sum.elim Prod.snd (fun _ => false) (e.symm x)
  let C (i : I) := (rowChannel W (fun b => e (Sum.inl (i,b)))).capacity
  have hp (i : I) : cellCapacity W label (.inl i) ≤ C i := by
    refine cellCapacity_le_rowChannel W label (.inl i) (fun b => e (.inl (i,b))) g ?_
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    rcases z with ⟨j,b⟩ | z <;> simp [label, g]
    rintro rfl
    rfl
  have hz (z : Z) : cellCapacity W label (.inr z) ≤ 0 := by
    let a (_ : Unit) := e (.inr z)
    have h : cellCapacity W label (.inr z) ≤ (rowChannel W a).capacity := by
      refine cellCapacity_le_rowChannel W label (.inr z) a (fun _ => ()) ?_
      intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      rcases y with ⟨i,b⟩ | y <;> simp [label, a]
      rintro rfl
      rfl
    exact h.trans (by simpa [log2] using Known.capacity_le_log_card_input (rowChannel W a))
  have hcard : (Fintype.card X : ℝ) = (Fintype.card I : ℝ) * 2 + Fintype.card Z := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    push_cast
    rfl
  refine (capacity_partition W label).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  apply Real.log_le_log (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (by norm_num) _)
    Finset.univ_nonempty)
  rw [Fintype.sum_sum_type, hcard, Finset.sum_sub_distrib]
  have hleft : (∑ i, (2 : ℝ) ^ cellCapacity W label (.inl i)) ≤ ∑ i, (2:ℝ) ^ C i :=
    Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_le (by norm_num) (hp i)
  have hright : (∑ z, (2 : ℝ) ^ cellCapacity W label (.inr z)) ≤ ∑ _ : Z, (1:ℝ) :=
    Finset.sum_le_sum fun z _ => by simpa using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (hz z)
  refine (add_le_add hleft hright).trans_eq ?_
  simp [C]
  ring

/-- The normalized and linearized disjoint-pair bounds for any injection of pairs. -/
theorem pair_deficit [Nonempty I] [Nonempty X] (W : DMC X Y)
    (e : I × Bool ↪ X) {m : ℕ} (hm : 0 < m) (hc : Fintype.card X = 2 ^ m) :
    let D := ∑ i, (2 - 2 ^ (rowChannel W (fun b => e (i,b))).capacity)
    W.capacity / m ≤ 1 + log2 (1 - D / 2 ^ m) / m ∧
    1 + log2 (1 - D / 2 ^ m) / m ≤ 1 - D / (2 ^ m * m * Real.log 2) := by
  classical
  intro D
  let S := Set.range e
  let f := (Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (↥(Sᶜ)))).trans (Equiv.Set.sumCompl S)
  have h : W.capacity ≤ log2 ((Fintype.card X : ℝ) - D) := disjoint_pair_partition W f
  have c : (Fintype.card X : ℝ) = 2 ^ m := by exact_mod_cast hc
  rw [c] at h
  have hcard : Fintype.card I * 2 ≤ Fintype.card X := by
    simpa using Fintype.card_le_of_injective e e.injective
  have hd : D < 2 ^ m := by
    rw [← c]
    calc
      D < ∑ _i : I, (2 : ℝ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun _ _ => sub_lt_self _ (Real.rpow_pos_of_pos (by norm_num) _))
      _ = (Fintype.card I : ℝ) * 2 := by simp
      _ ≤ _ := by exact_mod_cast hcard
  have ht : (0:ℝ) < 2 ^ m := by positivity
  have hn : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp : 0 < 1 - D / 2 ^ m := sub_pos.mpr ((div_lt_one ht).mpr hd)
  constructor
  · rw [show (2:ℝ)^m - D = 2^m * (1 - D / 2^m) by field_simp,
      log2_mul_pos ht hp, show log2 ((2:ℝ)^m) = m by
        unfold log2
        rw [Real.log_pow]
        field_simp] at h
    simpa only [add_div, div_self hn.ne'] using div_le_div_of_nonneg_right h hn.le
  · have hb := Real.log_le_sub_one_of_pos hp
    unfold log2
    field_simp at hb ⊢
    linarith

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``rowChannel_mutualInfo, ``cellCapacity_le_rowChannel,
      ``disjoint_pair_partition, ``pair_deficit] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
