module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.CircuitBounds

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity

namespace Circuits.BCircuit
variable {n m k : ℕ}

theorem fanSingle (cs : Fin k → BCircuit n 1) (x : Fin n → Bool) (i : Fin k) :
    (fanList k cs).eval x ⟨i.val, by simp⟩ = (cs i).eval x 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [fanList, comp_eval, wire_eval]
    cases i using Fin.cases with
    | zero => rw [fan_eval_left _ _ _ _ (by simp)]; rfl
    | succ j =>
      rw [fan_eval_right _ _ _ _ (by simp)]
      exact ih _ j

theorem muxStep_eval (c₀ c₁ : BCircuit n m) (x : Fin (n+1) → Bool) (i : Fin m) :
    (muxStep c₀ c₁).eval x i =
      if x 0 then c₁.eval (fun j => x j.succ) i else c₀.eval (fun j => x j.succ) i := by
  unfold muxStep
  simp only [comp_eval, wire_eval]
  rw [fanSingle _ _ i, comp_eval, mux1_eval]
  simp only [wire_eval, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl]
  rw [fan_eval_left _ _ _ _ (by simp), wire_eval, fan_eval_right _ _ _ _ (by simp),
    fan_eval_right _ _ _ _ (by simp; omega)]
  simp only [Fin.mk_zero, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [fan_eval_right _ _ _ _ (by simp), fan_eval_left _ _ _ _ (by simp)]
  simp only [comp_eval, Nat.add_sub_cancel_left]
  rw [show (wire (n := n+1) (fun j : Fin n => ⟨j.val+1, by omega⟩)).eval x = (fun j => x j.succ) from funext (fun j => wire_eval _ _ j)]

theorem ofFunc_eval (f : (Fin n → Bool) → Fin m → Bool) (x : Fin n → Bool) :
    (ofFunc f).eval x = f x := by
  induction n with
  | zero =>
    have h : (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Bool) = x :=
      funext fun i => Fin.elim0 i
    funext i
    simp only [ofFunc, constVec_eval, h]
  | succ n ih =>
    funext i
    rw [ofFunc, muxStep_eval, ih, ih]
    have h : Fin.cons (x 0) (fun j : Fin n => x j.succ) = x := by
      funext j
      cases j using Fin.cases <;> simp
    cases hx : x 0 <;> simp [hx] at h ⊢ <;> rw [h]

end Circuits.BCircuit

namespace CircuitBounds
open Circuits BCircuit
variable {N w : ℕ}

def offset (i : Fin N) (j : Fin w) : Fin (N*w) :=
  ⟨i.val*w+j.val, by
    have h := Nat.mul_le_mul_right w i.isLt
    rw [Nat.succ_mul] at h
    omega⟩

theorem offset_div (i : Fin N) (j : Fin w) : (offset i j).val / w = i.val := by
  simp [offset, Nat.mul_comm i.val w, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
    Nat.div_eq_of_lt j.isLt]

theorem offset_mod (i : Fin N) (j : Fin w) : (offset i j).val % w = j.val := by
  simp [offset, Nat.mul_comm i.val w, Nat.mod_eq_of_lt j.isLt]

theorem stage_eval (p : Fin N → Fin N) (x : Fin (N+N*w) → Bool)
    (i : Fin N) (j : Fin w) :
    (omegaStage N w p).eval x (offset i j) =
      if x (i.castAdd (N*w)) then x (Fin.natAdd N (offset (p i) j))
      else x (Fin.natAdd N (offset i j)) := by
  unfold omegaStage
  rw [comp_eval, wire_eval, fanSingle _ _ (offset i j), comp_eval, mux1_eval]
  simp only [wire_eval, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
    offset_div, offset_mod, Fin.eta]
  simp only [Fin.natAdd, offset, Nat.add_assoc]
  rfl

/-- A routed slot follows a path through the actual network, including the
stage-control prefix in its input and all rewiring of successive stages. -/
theorem path_eval (p : ℕ → Fin N → Fin N) (a : ℕ → Fin N)
    (L : ℕ) (x : Fin (L*N+N*w) → Bool) (j : Fin w)
    (h : ∀ t : ℕ, ∀ ht : t < L,
      (if x ⟨t*N+(a (t+1)).val, by
              have := Nat.mul_le_mul_right N ht
              rw [Nat.succ_mul] at this
              omega⟩
       then p t (a (t+1)) else a (t+1)) = a t) :
    (omegaNetwork N w p L).eval x (offset (a L) j) =
      x (Fin.natAdd (L*N) (offset (a 0) j)) := by
  induction L with
  | zero => rw [omegaNetwork, wire_eval]; rfl
  | succ L ih =>
    let prev : BCircuit ((L+1)*N+N*w) (L*N+N*w) :=
      wire fun i =>
        if hi : i.val < L*N then ⟨i.val, by rw [Nat.succ_mul]; omega⟩
        else ⟨(L+1)*N+(i.val-L*N), by omega⟩
    let ctrl : BCircuit ((L+1)*N+N*w) N :=
      wire fun i => ⟨L*N+i.val, by rw [Nat.succ_mul]; omega⟩
    have hs (i : Fin N) :
        (ctrl.fan ((omegaNetwork N w p L).comp prev)).eval x (Fin.natAdd N (offset i j)) =
        (omegaNetwork N w p L).eval (prev.eval x) (offset i j) := by
      rw [fan_eval_right _ _ _ _ (by simp [Fin.natAdd]), comp_eval]
      simp [Fin.natAdd]
    have hb := h L (lt_add_one _)
    have he : (omegaNetwork N w p (L+1)).eval x (offset (a (L+1)) j) =
        (omegaNetwork N w p L).eval (prev.eval x) (offset (a L) j) := by
      rw [omegaNetwork, comp_eval, stage_eval, fan_eval_left _ _ _ _ (by simp),
        hs, hs, wire_eval]
      split <;> rename_i hc
      · erw [ite_eq_left hc] at hb
        rw [hb]
      · erw [ite_eq_right hc] at hb
        rw [hb]
    rw [he, ih]
    · simp [prev, Fin.natAdd]
    · intro t ht
      have ht' := Nat.mul_le_mul_right N ht
      rw [Nat.succ_mul] at ht'
      have hl : t*N+(a (t+1)).val < L*N := by omega
      simp only [prev, wire_eval, dite_eq_left hl]
      exact h t (by omega)


variable {L m : ℕ}

/-- High source bits with the low t rank bits substituted. -/
def mix (s r : Fin (2^L)) (t : ℕ) : Fin (2^L) :=
  ⟨s.val ^^^ (s.val % 2^t) ^^^ (r.val % 2^t),
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow s.isLt ((Nat.mod_le _ _).trans_lt s.isLt))
      ((Nat.mod_le _ _).trans_lt r.isLt)⟩

theorem mix_bit (s r : Fin (2^L)) (t k : ℕ) :
    (mix s r t).val.testBit k = if k < t then r.val.testBit k else s.val.testBit k := by
  by_cases h : k < t <;> simp [mix, h]

theorem mix_zero (s r : Fin (2^L)) : mix s r 0 = s := by
  ext
  simp [mix, Nat.mod_one]

theorem mix_last (s r : Fin (2^L)) : mix s r L = r := by
  ext
  simp [mix, Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt r.isLt]

def toggle (L t : ℕ) (i : Fin (2^L)) : Fin (2^L) :=
  if ht : t < L then
    ⟨i.val ^^^ 2^t, Nat.xor_lt_two_pow i.isLt (Nat.pow_lt_pow_right (by decide) ht)⟩
  else i

theorem mix_step (s r : Fin (2^L)) {t : ℕ} (ht : t < L) :
    mix s r t = mix s r (t+1) ∨ toggle L t (mix s r (t+1)) = mix s r t := by
  by_cases h : s.val.testBit t = r.val.testBit t
  · left
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    rw [mix_bit, mix_bit]
    split_ifs <;> first | rfl | grind
  · right
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [toggle, dite_eq_left ht, Nat.testBit_xor, Nat.testBit_two_pow, mix_bit]
    by_cases hi : t = i
    · subst i
      cases hs : s.val.testBit t <;> cases hr : r.val.testBit t <;> simp_all
    · simp [hi, show i < t+1 ↔ i < t by omega]

theorem toggle_inv (L t : ℕ) (i : Fin (2^L)) : toggle L t (toggle L t i) = i := by
  by_cases ht : t < L
  · ext
    simp [toggle, ht, Nat.xor_assoc]
  · simp [toggle, ht]

def rankSlot (h : m ≤ 2^L) (i : Fin m) : Fin (2^L) := ⟨i.val, i.isLt.trans_le h⟩

theorem mix_inj (h : m ≤ 2^L) (s : Fin m → Fin (2^L)) (hs : StrictMono s)
    (t : ℕ) : Function.Injective (fun i => mix (s i) (rankSlot h i) t) := by
  let f : ℕ → ℕ := fun i => if hi : i < m then (s ⟨i,hi⟩).val else 0
  have hf : StrictMonoOn f (Set.Iio m) := by
    intro i hi j hj hij
    change i < m at hi
    change j < m at hj
    simp only [f, dite_eq_left hi, dite_eq_left hj]
    exact hs (show (⟨i,hi⟩ : Fin m) < ⟨j,hj⟩ from hij)
  intro i j hij
  have hb (k : ℕ) := congrArg (fun a : Fin (2^L) => a.val.testBit k) hij
  simp only [mix_bit, rankSlot] at hb
  apply Fin.ext
  apply routing (Nat.two_pow_pos t) f hf i.isLt j.isLt
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq
    intro k
    simpa [f, Nat.testBit_div_two_pow] using
      (show (s i).val.testBit (k+t) = (s j).val.testBit (k+t) by simpa using hb (k+t))
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < t
    · simpa [hk] using hb k
    · simp [hk]

/-- Compile any injective family of paths with stay-or-cross transitions to
a fixed-control Boolean circuit. Constants count against the work bound. -/
theorem path_circuit (p : ℕ → Fin N → Fin N) (a : ℕ → Fin m → Fin N)
    (ha : ∀ t, Function.Injective (a t))
    (hs : ∀ t, t < L → ∀ i, a t i = a (t+1) i ∨ p t (a (t+1) i) = a t i)
    (w : ℕ) :
    ∃ c : BCircuit (N*w) (N*w), c.size = L*N + 4*L*N*w ∧ c.depth ≤ 3*L ∧
      ∀ x i (j : Fin w), c.eval x (offset (a L i) j) = x (offset (a 0 i) j) := by
  classical
  let ctrl : Fin (L*N) → Bool := fun u =>
    decide (∃ i, (a (u.val / N + 1) i).val = u.val % N ∧
      a (u.val / N) i ≠ a (u.val / N + 1) i)
  let pre := (constVec (N*w) ctrl).fan (BCircuit.id (N*w))
  refine ⟨(omegaNetwork N w p L).comp pre, ?_, ?_, ?_⟩
  · simp [pre, BCircuit.id, omegaNetwork_size]
  · apply (comp_depth_le _ _).trans
    have hp := fan_depth_le (constVec (N*w) ctrl) (BCircuit.id (N*w))
    have hn := omegaNetwork_depth_le N w p L
    simp only [BCircuit.id, wire_depth, constVec_depth] at hp
    unfold pre BCircuit.id
    omega
  · intro x i j
    rw [comp_eval, path_eval p (fun t => a t i)]
    · unfold pre BCircuit.id
      rw [fan_eval_right _ _ _ _ (by simp [Fin.natAdd]), wire_eval]
      simp [Fin.natAdd]
    · intro t ht
      have hm := Nat.mul_le_mul_right N ht
      rw [Nat.succ_mul] at hm
      have hN : 0 < N := Nat.zero_lt_of_lt (a (t+1) i).isLt
      have hh : t*N+(a (t+1) i).val < L*N := by omega
      have hd : (t*N+(a (t+1) i).val) / N = t := by
        rw [Nat.mul_comm t N, Nat.mul_add_div hN, Nat.div_eq_of_lt (a (t+1) i).isLt,
          Nat.add_zero]
      have hr : (t*N+(a (t+1) i).val) % N = (a (t+1) i).val := by
        simp [Nat.mul_comm t N, Nat.mod_eq_of_lt (a (t+1) i).isLt]
      unfold pre
      rw [fan_eval_left _ _ _ _ hh, constVec_eval]
      simp only [ctrl, hd, hr, decide_eq_true_eq]
      split
      · next he =>
          obtain ⟨u, hu, hn⟩ := he
          have := ha (t+1) (Fin.ext hu)
          subst u
          exact (hs t ht i).resolve_left hn
      · next he =>
          by_contra hn
          exact he ⟨i, rfl, Ne.symm hn⟩

/-- Concentration followed by distribution, with all payload bits and
hardwired controls charged. The two increasing address lists are fixed. -/
theorem omega_pair (h : m ≤ 2^L) (s d : Fin m → Fin (2^L))
    (hs : StrictMono s) (hd : StrictMono d) (w : ℕ) :
    ∃ c : BCircuit (2^L*w) (2^L*w),
      c.size = 2*(L*2^L + 4*L*2^L*w) ∧ c.depth ≤ 6*L ∧
      ∀ x i (j : Fin w), c.eval x (offset (d i) j) = x (offset (s i) j) := by
  obtain ⟨c, hc, hcd, hce⟩ := path_circuit (L := L) (toggle L)
    (fun t i => mix (s i) (rankSlot h i) t) (mix_inj h s hs)
    (fun _ ht i => mix_step (s i) _ ht) w
  obtain ⟨b, hb, hbd, hbe⟩ := path_circuit (L := L) (fun t => toggle L (L-(t+1)))
    (fun t i => mix (d i) (rankSlot h i) (L-t)) (fun t => mix_inj h d hd _) (by
      intro t ht i
      rw [show L-t = L-(t+1)+1 by omega]
      rcases mix_step (d i) (rankSlot h i) (show L-(t+1) < L by omega) with he | he
      · exact Or.inl he.symm
      · right
        rw [← he, toggle_inv]) w
  refine ⟨b.comp c, ?_, (comp_depth_le _ _).trans (by omega), ?_⟩
  · rw [comp_size, hc, hb, two_mul]
  · intro x i j
    simp only [mix_zero, mix_last, Nat.sub_self, Nat.sub_zero] at hce hbe
    rw [comp_eval, hbe, hce]

end CircuitBounds
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity
