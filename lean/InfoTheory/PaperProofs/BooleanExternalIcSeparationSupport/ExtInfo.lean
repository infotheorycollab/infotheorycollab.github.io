import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Protocol

/-! External information of protocols with flat conditional transcript laws, and the strictly
alternating form of a protocol whose speaker order is fixed in advance. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory InfoTheory.Bridge

noncomputable section

theorem log2_two_pow (m : ℕ) : log2 ((2 : ℝ) ^ m) = m := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [log2, Real.log_pow]
  field_simp

theorem log2_two_pow_inv (m : ℕ) : log2 ((2 : ℝ) ^ m)⁻¹ = -m := by
  rw [← log2_two_pow m]
  simp only [log2, Real.log_inv]
  ring

theorem negPLogP_of_nonneg {p : ℝ} (hp : 0 ≤ p) : negPLogP p = -p * log2 p := by
  unfold negPLogP
  split_ifs with h
  · rw [le_antisymm h hp]
    simp
  · rfl

/-- Pointwise mass at most `δ` forces entropy at least `-log₂ δ`. -/
theorem entropy_ge_of_pmf_le {α : Type*} [Fintype α] (P : ProbDist α) {δ : ℝ}
    (h : ∀ a, P.pmf a ≤ δ) : -log2 δ ≤ shannonEntropy P := by
  have h1 (a : α) : P.pmf a * -log2 δ ≤ negPLogP (P.pmf a) := by
    rw [negPLogP_of_nonneg (P.nonneg a)]
    rcases (P.nonneg a).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have h2 : log2 (P.pmf a) ≤ log2 δ :=
        div_le_div_of_nonneg_right (Real.log_le_log h0 (h a)) (Real.log_nonneg (by norm_num))
      nlinarith
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
  rw [← Finset.sum_mul, P.sum_one, one_mul] at h2
  exact h2

theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) :
    P = Q := by
  cases P
  cases Q
  congr
  exact funext h

theorem map_pmf {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (P : ProbDist α)
    (f : α → β) (b : β) : (P.map f).pmf b = ∑ a, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map
  exact Finset.sum_congr rfl fun a _ => by congr

/-- An injective relabelling of the second variable preserves conditional mutual information. -/
theorem condMutualInfo_map_mid {α β β' γ : Type*} [Fintype α] [Fintype β] [Fintype β']
    [Fintype γ] (P : ProbDist (α × β × γ)) {f : β → β'} (hf : Function.Injective f) :
    condMutualInfo (P.map (fun t => (t.1, f t.2.1, t.2.2))) = condMutualInfo P := by
  have hinj : Function.Injective (fun t : β × γ => (f t.1, t.2)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨hf h.1, h.2⟩
  have hinj' : Function.Injective (fun t : α × β × γ => (t.1, f t.2.1, t.2.2)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, hf h.2.1, h.2.2⟩
  have h1 : shannonEntropy (P.map (fun t => (f t.2.1, t.2.2))) =
      shannonEntropy (P.map (fun t => (t.2.1, t.2.2))) := by
    rw [← shannonEntropy_map_injective (P.map (fun t => (t.2.1, t.2.2)))
      (f := fun t : β × γ => (f t.1, t.2)) hinj, map_comp_eq]
    rfl
  have h2 : shannonEntropy (P.map (fun t => (t.1, f t.2.1, t.2.2))) = shannonEntropy P :=
    shannonEntropy_map_injective P hinj'
  unfold condMutualInfo
  simp only [map_comp_eq, h2]
  change _ + shannonEntropy (P.map (fun t => (f t.2.1, t.2.2))) - _ - _ = _
  rw [h1]
  rfl

/-- If every conditional law of `T` given the inputs takes only the values `0` and `δ`, then
`I(S; T) = H(T) - log₂ (1/δ)`. -/
theorem condMutualInfo_flat {S T : Type*} [Fintype S] [Fintype T] (μ : ProbDist S)
    (Q : ProbDist (S × T × Unit)) (κ : S → T → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ s t u, Q.pmf (s, t, u) = μ.pmf s * κ s t) (hκ : ∀ s t, κ s t = 0 ∨ κ s t = δ)
    (h1 : ∀ s, (∑ t, κ s t) = 1) :
    condMutualInfo Q = shannonEntropy (Q.map (fun t => t.2.1)) + log2 δ := by
  classical
  have hxz : shannonEntropy (Q.map (fun t => (t.1, t.2.2))) = shannonEntropy μ := by
    have h : Q.map (fun t => (t.1, t.2.2)) = μ.map (fun s => (s, ())) := by
      refine probDist_ext fun p => ?_
      obtain ⟨s, u⟩ := p
      rw [map_pmf, map_pmf, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Finset.sum_singleton, hQ, Prod.mk.injEq, and_true]
      by_cases hs : s' = s
      · simp only [hs, ↓reduceIte, ← Finset.mul_sum, h1, mul_one]
      · simp [hs]
    rw [h]
    exact shannonEntropy_map_injective μ fun a b h => congrArg Prod.fst h
  have hyz : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) =
      shannonEntropy (Q.map (fun t => t.2.1)) := by
    rw [← shannonEntropy_map_injective (Q.map (fun t => t.2.1)) (f := fun t : T => (t, ()))
      (fun a b h => congrArg Prod.fst h), map_comp_eq]
    rfl
  have hz : shannonEntropy (Q.map (fun t => t.2.2)) = 0 := by
    have h : (Q.map (fun t => t.2.2)).pmf () = 1 := by
      have h2 := (Q.map (fun t => t.2.2)).sum_one
      simpa using h2
    unfold shannonEntropy
    simp only [Finset.univ_unique, Finset.sum_singleton]
    change negPLogP ((Q.map (fun t => t.2.2)).pmf ()) = 0
    rw [h]
    simp [negPLogP, log2]
  have hQe : shannonEntropy Q = shannonEntropy μ - log2 δ := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    have h2 (s : S) : (∑ p : T × Unit, negPLogP (Q.pmf (s, p))) =
        negPLogP (μ.pmf s) - μ.pmf s * log2 δ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Finset.sum_singleton, hQ]
      have h3 (t : T) : negPLogP (μ.pmf s * κ s t) =
          κ s t * (negPLogP (μ.pmf s) - μ.pmf s * log2 δ) := by
        rcases hκ s t with h0 | h0
        · simp [h0, negPLogP]
        · rw [h0, negPLogP_of_nonneg (mul_nonneg (μ.nonneg s) hδ.le),
            negPLogP_of_nonneg (μ.nonneg s)]
          rcases (μ.nonneg s).eq_or_lt with h4 | h4
          · rw [← h4]
            simp
          · rw [log2_mul_pos h4 hδ]
            ring
      simp only [h3, ← Finset.sum_mul, h1, one_mul]
    simp only [h2, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
  unfold condMutualInfo
  simp only [hxz, hyz, hz, hQe]
  ring

/-! ### Strict alternation -/

/-- Interleave a message sequence with dummy `false` bits of the silent party. Slot `s` occupies
the two rounds `2s` (Alice) and `2s+1` (Bob). -/
def spreadBits (own : ℕ → Bool) {N : ℕ} (T : Hist N) : Hist (2 * N) := fun t =>
  if own (t.1 / 2) = decide (t.1 % 2 = 0) then T ⟨t.1 / 2, by omega⟩ else false

/-- Remove the dummy bits. -/
def thinBits (own : ℕ → Bool) {t : ℕ} (T : Hist t) : Hist (t / 2) := fun s =>
  T ⟨if own s then 2 * s.1 else 2 * s.1 + 1, by split_ifs <;> omega⟩

theorem spreadBits_slot (own : ℕ → Bool) {N : ℕ} (T : Hist N) (s : ℕ) (hs : s < N)
    (h : (if own s then 2 * s else 2 * s + 1) < 2 * N) :
    spreadBits own T ⟨if own s then 2 * s else 2 * s + 1, h⟩ = T ⟨s, hs⟩ := by
  have h1 : (if own s then 2 * s else 2 * s + 1) / 2 = s := by split_ifs <;> omega
  have h2 : own s = decide ((if own s then 2 * s else 2 * s + 1) % 2 = 0) := by
    cases hb : own s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      rw [decide_eq_false_iff_not]
      omega
    · simp
  unfold spreadBits
  simp only [h1]
  rw [ite_eq_left h2]

theorem thin_take_spread (own : ℕ → Bool) {N : ℕ} (T : Hist N) (t : ℕ) (ht : t ≤ 2 * N) :
    thinBits own (takeBits (spreadBits own T) t ht) = takeBits T (t / 2) (by omega) := by
  funext s
  exact spreadBits_slot own T s.1 (by omega) _

theorem spreadBits_injective (own : ℕ → Bool) (N : ℕ) :
    Function.Injective (spreadBits own (N := N)) := by
  intro T T' h
  funext s
  have h1 : (if own s then 2 * s.1 else 2 * s.1 + 1) < 2 * N := by split_ifs <;> omega
  rw [← spreadBits_slot own T s.1 s.2 h1, h, spreadBits_slot own T' s.1 s.2 h1]

section Alternate

variable {X Y Pub PA PB : Type} [Fintype Pub] [Fintype PA] [Fintype PB]

/-- The strictly alternating form of a protocol whose speaker order `own` is fixed in advance:
Alice speaks in even rounds, Bob in odd rounds, and the silent party sends `false`. -/
def Protocol.alternate (π : Protocol X Y Pub PA PB) (own : ℕ → Bool) :
    Protocol X Y Pub PA PB where
  pub := π.pub
  privA := π.privA
  privB := π.privB
  owner _ t _ := decide (t % 2 = 0)
  alice r a x t T := if own (t / 2) then π.alice r a x (t / 2) (thinBits own T) else false
  bob r b y t T := if own (t / 2) then false else π.bob r b y (t / 2) (thinBits own T)

theorem Protocol.alternate_run (π : Protocol X Y Pub PA PB) (own : ℕ → Bool)
    (hown : ∀ r t T, π.owner r t T = own t) (c : Pub × PA × PB) (x : X) (y : Y) (N : ℕ) :
    (π.alternate own).run c x y (2 * N) = spreadBits own (π.run c x y N) := by
  refine (histRun_eq_iff _ _).mpr fun t ht => ?_
  have hs : t / 2 < N := by omega
  have hthin := thin_take_spread own (π.run c x y N) t ht.le
  rw [Protocol.run_take] at hthin
  have hbit : (π.run c x y N) ⟨t / 2, hs⟩ = π.next c x y (t / 2) (π.run c x y (t / 2)) :=
    histRun_apply _ hs
  unfold Protocol.next at hbit ⊢
  rw [hown] at hbit
  simp only [Protocol.alternate, spreadBits, hthin, hbit]
  by_cases h1 : t % 2 = 0 <;> cases h2 : own (t / 2) <;> simp [h1]

theorem Protocol.alternate_extInfo [Fintype X] [Fintype Y] (π : Protocol X Y Pub PA PB)
    (own : ℕ → Bool) (hown : ∀ r t T, π.owner r t T = own t) (N : ℕ) (μ : ProbDist (X × Y)) :
    (π.alternate own).extInfo (2 * N) μ = π.extInfo N μ := by
  unfold Protocol.extInfo
  rw [← condMutualInfo_map_mid _ (spreadBits_injective own N), map_comp_eq]
  refine congrArg condMutualInfo ?_
  change (μ.prod π.coins).map _ = (μ.prod π.coins).map _
  congr 1
  funext p
  simp only [Function.comp_apply, π.alternate_run own hown]

/-- Strict alternation of a Boolean protocol. -/
def BoolProtocol.alternate {N : ℕ} (π : BoolProtocol X Y N Pub PA PB) (own : ℕ → Bool) :
    BoolProtocol X Y (2 * N) Pub PA PB where
  toProtocol := π.toProtocol.alternate own
  out r T := π.out r (takeBits (thinBits own T) N (by omega))

theorem BoolProtocol.alternate_error [Fintype X] [Fintype Y] {N : ℕ}
    (π : BoolProtocol X Y N Pub PA PB) (own : ℕ → Bool) (hown : ∀ r t T, π.owner r t T = own t)
    (μ : ProbDist (X × Y)) (f : X × Y → Bool) : (π.alternate own).error μ f = π.error μ f := by
  unfold BoolProtocol.error
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (π.alternate own).out p.2.1 ((π.alternate own).run p.2 p.1.1 p.1.2 (2 * N)) =
      π.out p.2.1 (π.run p.2 p.1.1 p.1.2 N) := by
    change π.out p.2.1 (takeBits (thinBits own
      ((π.toProtocol.alternate own).run p.2 p.1.1 p.1.2 (2 * N))) N _) = _
    rw [π.toProtocol.alternate_run own hown]
    refine congrArg (π.out p.2.1) (funext fun s => ?_)
    exact spreadBits_slot own _ s.1 s.2 _
  rw [h1]
  rfl

end Alternate

/-- External information of a protocol with constant public coins, uniform private coins and flat
transcript laws. -/
theorem extInfo_flat {X Y PA PB : Type} [Fintype X] [Fintype Y] [Fintype PA] [Fintype PB]
    (π : Protocol X Y Unit PA PB) (N : ℕ) (μ : ProbDist (X × Y)) {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ xy : X × Y, ∀ t : Hist N,
      (∑ c, if π.run c xy.1 xy.2 N = t then π.coins.pmf c else 0) = 0 ∨
      (∑ c, if π.run c xy.1 xy.2 N = t then π.coins.pmf c else 0) = δ) :
    ∃ P : ProbDist (Hist N),
      (∀ t, P.pmf t = ∑ xy, μ.pmf xy *
        ∑ c, if π.run c xy.1 xy.2 N = t then π.coins.pmf c else 0) ∧
      π.extInfo N μ = shannonEntropy P + log2 δ := by
  classical
  let κ : X × Y → Hist N → ℝ := fun xy t => ∑ c, if π.run c xy.1 xy.2 N = t then π.coins.pmf c else 0
  have hQ (s : X × Y) (t : Hist N) (u : Unit) :
      ((μ.prod π.coins).map (fun p => (p.1, π.run p.2 p.1.1 p.1.2 N, p.2.1))).pmf (s, t, u) =
        μ.pmf s * κ s t := by
    rw [map_pmf, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · simp only [κ, Finset.mul_sum, Prod.mk.injEq, true_and, and_true, mul_ite, mul_zero,
        ProbDist.prod]
    · intro s' _ hs
      simp [hs]
    · simp
  have h1 (s : X × Y) : (∑ t, κ s t) = 1 := by
    simp only [κ]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ProbDist.sum_one]
  refine ⟨_, fun t => ?_, condMutualInfo_flat μ _ κ hδ hQ hκ h1⟩
  rw [map_pmf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, hQ, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rfl

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
