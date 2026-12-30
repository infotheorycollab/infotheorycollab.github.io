import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Positions
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Hbar

/-! # Lemma 3: the tail-swap coupling. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ} {m : ℕ}

/-- Two histories meet among the cumulative lengths `L_1, …, L_k`. -/
def meets (k : ℕ) (h h' : Fin m → Option Bool) : Prop := ∃ j, 1 ≤ j ∧ j ≤ k ∧ Lc j h = Lc j h'

/-- The first meeting time. -/
def tau (k : ℕ) (h h' : Fin m → Option Bool) : ℕ := if hm : meets k h h' then Nat.find hm else 0

theorem tau_spec {k : ℕ} {h h' : Fin m → Option Bool} (hm : meets k h h') :
    1 ≤ tau k h h' ∧ tau k h h' ≤ k ∧ Lc (tau k h h') h = Lc (tau k h h') h' := by
  unfold tau; rw [dif_pos hm]; exact Nat.find_spec hm

theorem tau_min {k : ℕ} {h h' : Fin m → Option Bool} (hm : meets k h h') {j : ℕ}
    (hj : j < tau k h h') : ¬ (1 ≤ j ∧ j ≤ k ∧ Lc j h = Lc j h') := by
  unfold tau at hj; rw [dif_pos hm] at hj; exact Nat.find_min hm hj

theorem meets_comm {k : ℕ} {h h' : Fin m → Option Bool} : meets k h h' ↔ meets k h' h := by
  unfold meets; constructor <;> rintro ⟨j, a, b, c⟩ <;> exact ⟨j, a, b, c.symm⟩

/-- The swapped pair meets at the same time. -/
theorem swap_meets {k : ℕ} {h h' : Fin m → Option Bool} (hm : meets k h h') :
    meets k (mix (tau k h h') h h') (mix (tau k h h') h' h) ∧
      tau k (mix (tau k h h') h h') (mix (tau k h h') h' h) = tau k h h' := by
  obtain ⟨h1, h2, h3⟩ := tau_spec hm
  set τ := tau k h h'
  have hm' : meets k (mix τ h h') (mix τ h' h) :=
    ⟨τ, h1, h2, by rw [Lc_mix le_rfl, Lc_mix le_rfl, h3]⟩
  refine ⟨hm', ?_⟩
  unfold tau; rw [dif_pos hm']
  apply le_antisymm
  · exact Nat.find_min' hm' ⟨h1, h2, by rw [Lc_mix le_rfl, Lc_mix le_rfl, h3]⟩
  · rcases Nat.lt_or_ge (Nat.find hm') τ with hlt | hge
    · exfalso
      obtain ⟨a1, a2, a3⟩ := Nat.find_spec hm'
      rw [Lc_mix hlt.le, Lc_mix hlt.le] at a3
      exact tau_min hm hlt ⟨a1, a2, a3⟩
    · exact hge

/-- The class weight: the prior restricted to histories whose first `m` outputs are `ys`. -/
def cls (p : ℝ) (x : Fin m → Bool) (ys : List Bool) (h : Fin m → Option Bool) : ℝ :=
  if (out x h).take m = ys then hw p h else 0

theorem cls_nonneg (hp : 0 < p) (hp1 : p < 1) (x : Fin m → Bool) (ys : List Bool)
    (h : Fin m → Option Bool) : 0 ≤ cls p x ys h := by
  unfold cls; split_ifs; exact hw_nonneg hp hp1 h; exact le_rfl

theorem take_append_of_le {A B : List Bool} {n : ℕ} (hA : A.length ≤ n) :
    (A ++ B).take n = A ++ B.take (n - A.length) := by
  rw [List.take_append, List.take_of_length_le hA]

theorem drop_append_of_le {A B : List Bool} {n : ℕ} (hA : A.length ≤ n) :
    (A ++ B).drop n = B.drop (n - A.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le hA, List.nil_append]

/-- The swapped histories are consistent with `ys` and the first one carries the tail of `h'`. -/
theorem swap_consistent {k : ℕ} (hk : 2 * k ≤ m) (x : Fin m → Bool) {ys : List Bool}
    {h h' : Fin m → Option Bool} (hm : meets k h h') (hc : (out x h).take m = ys)
    (hc' : (out x h').take m = ys) :
    (out x (mix (tau k h h') h h')).take m = ys ∧
      (out x (mix (tau k h h') h h')).drop m = (out x h').drop m := by
  obtain ⟨h1, h2, h3⟩ := tau_spec hm
  set τ := tau k h h'
  have hL : (pre τ x h).length ≤ m := by
    rw [length_pre]; have := Lc_le_two_mul τ h; omega
  have hL' : (pre τ x h').length ≤ m := by
    rw [length_pre]; have := Lc_le_two_mul τ h'; omega
  have hlen : (pre τ x h).length = (pre τ x h').length := by rw [length_pre, length_pre, h3]
  have e : out x (mix τ h h') = pre τ x h ++ suf τ x h' := by
    rw [out_eq_pre_suf τ, pre_mix, suf_mix]
  rw [out_eq_pre_suf τ x h, take_append_of_le hL] at hc
  rw [out_eq_pre_suf τ x h', take_append_of_le hL'] at hc'
  have hpre : pre τ x h = pre τ x h' := by
    have := hc.trans hc'.symm
    exact (List.append_inj this hlen).1
  refine ⟨?_, ?_⟩
  · rw [e, take_append_of_le hL, hpre, ← hc']
  · rw [e, out_eq_pre_suf τ x h', drop_append_of_le hL, drop_append_of_le hL', hlen]

theorem swap_consistent' {k : ℕ} (hk : 2 * k ≤ m) (x : Fin m → Bool) {ys : List Bool}
    {h h' : Fin m → Option Bool} (hm : meets k h h') (hc : (out x h).take m = ys)
    (hc' : (out x h').take m = ys) :
    (out x (mix (tau k h h') h' h)).take m = ys ∧
      (out x (mix (tau k h h') h' h)).drop m = (out x h).drop m := by
  have hm' := meets_comm.1 hm
  have ht : tau k h' h = tau k h h' := by
    unfold tau; rw [dif_pos hm, dif_pos hm']
    apply le_antisymm
    · exact Nat.find_min' hm' (let s := Nat.find_spec hm; ⟨s.1, s.2.1, s.2.2.symm⟩)
    · exact Nat.find_min' hm (let s := Nat.find_spec hm'; ⟨s.1, s.2.1, s.2.2.symm⟩)
  have := swap_consistent hk x hm' hc' hc
  rwa [ht] at this

/-- The pair event: meeting and both histories in the class `ys`. -/
def Mev (k : ℕ) (x : Fin m → Bool) (ys : List Bool) (ω : (Fin m → Option Bool) × (Fin m → Option Bool)) :
    Prop := meets k ω.1 ω.2 ∧ (out x ω.1).take m = ys ∧ (out x ω.2).take m = ys

/-- The tail swap, extended by the identity off the meeting event. -/
def swapMap (k : ℕ) (x : Fin m → Bool) (ys : List Bool)
    (ω : (Fin m → Option Bool) × (Fin m → Option Bool)) :
    (Fin m → Option Bool) × (Fin m → Option Bool) :=
  if Mev k x ys ω then (mix (tau k ω.1 ω.2) ω.1 ω.2, mix (tau k ω.1 ω.2) ω.2 ω.1) else ω

theorem swapMap_mem {k : ℕ} (hk : 2 * k ≤ m) (x : Fin m → Bool) (ys : List Bool)
    {ω : (Fin m → Option Bool) × (Fin m → Option Bool)} (hω : Mev k x ys ω) :
    Mev k x ys (swapMap k x ys ω) := by
  unfold swapMap; rw [if_pos hω]
  exact ⟨(swap_meets hω.1).1, (swap_consistent hk x hω.1 hω.2.1 hω.2.2).1,
    (swap_consistent' hk x hω.1 hω.2.1 hω.2.2).1⟩

theorem swapMap_invol {k : ℕ} (hk : 2 * k ≤ m) (x : Fin m → Bool) (ys : List Bool) :
    Function.Involutive (swapMap k x ys) := by
  intro ω
  by_cases hω : Mev k x ys ω
  · have h2 := swapMap_mem hk x ys hω
    have ht := (swap_meets hω.1).2
    unfold swapMap at h2 ⊢
    rw [if_pos hω] at h2 ⊢
    rw [if_pos h2]
    simp only [ht, mix_mix]
  · unfold swapMap; rw [if_neg hω, if_neg hω]

/-- Integral of a function against the involution. -/
theorem sum_swapMap {k : ℕ} (hk : 2 * k ≤ m) (x : Fin m → Bool) (ys : List Bool)
    (G : (Fin m → Option Bool) × (Fin m → Option Bool) → ℝ) :
    ∑ ω, G ω = ∑ ω, G (swapMap k x ys ω) :=
  (Equiv.sum_comp (swapMap_invol hk x ys).toPerm G).symm

/-- The tail variable `T`. -/
def tailV (x : Fin m → Bool) (h : Fin m → Option Bool) : List Bool := (out x h).drop m

/-- Indicator as a real number. -/
def ind (b : Prop) : ℝ := if b then 1 else 0

theorem cls_eq_zero_of {x : Fin m → Bool} {ys : List Bool} {h : Fin m → Option Bool}
    (hc : ¬ (out x h).take m = ys) : cls p x ys h = 0 := by unfold cls; rw [if_neg hc]

/-- The meeting part cancels: `Σ_M W [T h = t] ([A₁ h] - [A₁ h']) = 0`. -/
theorem meet_part_zero {k : ℕ} (hk : 2 * k ≤ m) (hk1 : 1 ≤ k) (x : Fin m → Bool) (ys : List Bool)
    (t : List Bool) :
    ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
      (if Mev k x ys ω then cls p x ys ω.1 * cls p x ys ω.2 *
        (ind (tailV x ω.1 = t) * (ind (A1 ω.1 = true) - ind (A1 ω.2 = true))) else 0) = 0 := by
  unfold tailV
  -- first: the swap replaces the tail of `h` by the tail of `h'`
  have s1 : ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
      (if Mev k x ys ω then cls p x ys ω.1 * cls p x ys ω.2 *
        (ind ((out x ω.1).drop m = t) * ind (A1 ω.1 = true)) else 0) =
      ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
      (if Mev k x ys ω then cls p x ys ω.1 * cls p x ys ω.2 *
        (ind ((out x ω.2).drop m = t) * ind (A1 ω.1 = true)) else 0) := by
    rw [sum_swapMap hk x ys]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hω : Mev k x ys ω
    · have hmem := swapMap_mem hk x ys hω
      rw [if_pos hmem, if_pos hω]
      obtain ⟨c1, d1⟩ := swap_consistent hk x hω.1 hω.2.1 hω.2.2
      obtain ⟨c2, _⟩ := swap_consistent' hk x hω.1 hω.2.1 hω.2.2
      have ht := tau_spec hω.1
      unfold swapMap; rw [if_pos hω]
      dsimp only
      have hw2 := hw_mix p (tau k ω.1 ω.2) ω.1 ω.2
      unfold cls
      rw [if_pos c1, if_pos c2, if_pos hω.2.1, if_pos hω.2.2, hw2, d1, A1_mix ht.1]
    · have : ¬ Mev k x ys (swapMap k x ys ω) := by
        intro h'; unfold swapMap at h'; rw [if_neg hω] at h'; exact hω h'
      rw [if_neg this, if_neg hω]
  -- second: exchanging the roles of the two histories
  have s2 : ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
      (if Mev k x ys ω then cls p x ys ω.1 * cls p x ys ω.2 *
        (ind ((out x ω.1).drop m = t) * ind (A1 ω.2 = true)) else 0) =
      ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
      (if Mev k x ys ω then cls p x ys ω.1 * cls p x ys ω.2 *
        (ind ((out x ω.2).drop m = t) * ind (A1 ω.1 = true)) else 0) := by
    rw [← (Equiv.prodComm _ _).sum_comp]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    have : Mev k x ys ω.swap ↔ Mev k x ys ω := by
      unfold Mev; simp only [Prod.fst_swap, Prod.snd_swap]; rw [meets_comm]; tauto
    by_cases hω : Mev k x ys ω
    · simp only [this, hω, ite_true]; ring
    · simp only [this, hω, ite_false]
  have : ∀ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
      (if Mev k x ys ω then cls p x ys ω.1 * cls p x ys ω.2 *
        (ind ((out x ω.1).drop m = t) * (ind (A1 ω.1 = true) - ind (A1 ω.2 = true))) else 0) =
      (if Mev k x ys ω then cls p x ys ω.1 * cls p x ys ω.2 *
        (ind ((out x ω.1).drop m = t) * ind (A1 ω.1 = true)) else 0) -
      (if Mev k x ys ω then cls p x ys ω.1 * cls p x ys ω.2 *
        (ind ((out x ω.1).drop m = t) * ind (A1 ω.2 = true)) else 0) := by
    intro ω; split_ifs <;> ring
  simp_rw [this, sum_sub_distrib]
  rw [s1, s2, sub_self]

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
